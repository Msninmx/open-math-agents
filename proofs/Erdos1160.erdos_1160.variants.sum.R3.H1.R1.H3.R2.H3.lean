import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R2
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Factorization.Basic

/-!
Each tuple of prime-power group classes gives a distinct class at the product
order. The proof that the set of order-n classes is finite is adapted from
@ahmeterdempmk's open-math-agents PR #6901.
-/

open CategoryTheory Finset

namespace Erdos1160.SylowProduct

private theorem nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) : Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

/-- The chosen representative of a class of groups of order `n` has order `n`. -/
private theorem card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  have h : Nonempty (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) ≅ G) :=
    Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨i⟩ := h
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

/-- There are finitely many classes of groups of order `n`: transporting the multiplication of a
representative to `Fin n` gives a table, and classes with equal tables are equal. -/
private theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n} with hS
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

private theorem factor_equiv_sylow {B H : Type} [Group B] [Finite B] [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] (f : H →* B) (hf : Function.Injective f)
    (hc : Nat.card H = p^(Nat.card B).factorization p) (S : Sylow p B) : Nonempty (H ≃* S) := by
  let e := MonoidHom.ofInjective hf
  have hcard : Nat.card f.range = p^(Nat.card B).factorization p :=
    (Nat.card_congr e.toEquiv).symm.trans hc
  obtain ⟨T,hT⟩ := (IsPGroup.of_card hcard).exists_le_sylow
  have eq : f.range = (T : Subgroup B) := Subgroup.eq_of_le_of_card_ge hT
    (T.card_eq_multiplicity.trans hcard.symm).le
  exact ⟨(e.trans (MulEquiv.subgroupCongr eq)).trans (T.equiv S)⟩

/-- Isomorphism classes multiply along the prime-power factors of every positive order. -/
theorem prime_power_product_le {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, g (p^n.factorization p) ≤ g n := by
  classical
  let C (m : ℕ) := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = m}
  letI (m : ℕ) : Finite (C m) := (classes_finite m).to_subtype
  let rep {m : ℕ} (x : C m) : FiniteGrp.{0} := x.property.choose
  have size {m : ℕ} (x : C m) : Nat.card (rep x)=m := x.property.choose_spec.1
  let A := (p : n.primeFactors) → C (p.val ^ n.factorization p)
  let B (u : A) := (p : n.primeFactors) → (rep (u p))
  have card (u : A) : Nat.card (B u) = n := by
    calc
      _ = ∏ p : n.primeFactors, Nat.card (rep (u p)) := Nat.card_pi
      _ = ∏ p : n.primeFactors, p.val ^ n.factorization p := Finset.prod_congr rfl (fun p _ => size (u p))
      _ = n := (Nat.prod_primeFactors_coe_pow_factorization hn).symm
  let encode (u : A) : C n := ⟨Quotient.mk _ (FiniteGrp.of (B u)), _, card u, rfl⟩
  have inj : Function.Injective encode := by
    intro u v huv
    have hclass : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (B u)) =
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (B v)) := congrArg Subtype.val huv
    obtain ⟨e⟩ := nonempty_mulEquiv_of_iso (Quotient.exact hclass).some
    funext p
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let S : Sylow p.val (B v) := default
    let incl (w : A) : rep (w p) →* B w := MonoidHom.mulSingle (fun j => rep (w j)) p
    have inclInj (w : A) : Function.Injective (incl w) := by
      intro x y h
      have h' := congrFun h p
      change Pi.mulSingle (M := fun j => (rep (w j) : Type)) p x p =
        Pi.mulSingle (M := fun j => (rep (w j) : Type)) p y p at h'
      simpa only [Pi.mulSingle_eq_same] using h' 
    have order (w : A) : Nat.card (rep (w p)) = p.val^(Nat.card (B v)).factorization p := by
      rw [card v, size]
    obtain ⟨eu⟩ := factor_equiv_sylow (e.toMonoidHom.comp (incl u)) (e.injective.comp (inclInj u)) (order u) S
    obtain ⟨ev⟩ := factor_equiv_sylow (incl v) (inclInj v) (order v) S
    apply Subtype.ext
    calc
      (u p).val = Quotient.mk _ (rep (u p)) := (u p).property.choose_spec.2.symm
      _ = Quotient.mk _ (rep (v p)) := Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
        (X := (rep (u p)).toGrp) (Y := (rep (v p)).toGrp) (eu.trans ev.symm))⟩
      _ = (v p).val := (v p).property.choose_spec.2
  calc
    _ = ∏ p : n.primeFactors, Nat.card (C (p.val ^ n.factorization p)) :=
      (Finset.prod_finset_coe (fun p => g (p^n.factorization p)) _).symm
    _ = Nat.card A := Nat.card_pi.symm
    _ ≤ Nat.card (C n) := Nat.card_le_card_of_injective _ inj
    _ = g n := rfl

theorem odd_prime_power_product_le (n : ℕ) (hn : Odd n) :
    ∏ p ∈ n.primeFactors, g (p^n.factorization p) ≤ g n :=
  prime_power_product_le (by obtain ⟨k,hk⟩ := hn; omega)

/-- A list of at most `g (2^a) * g q` possible Sylow tuples covers the groups
of order `2^a * q` for odd `q`. -/
theorem bounded_profile_cover (a q : ℕ) (odd : Odd q) :
    ∃ U : Fin (g (2^a)*g q) → (2^a*q).primeFactors → FiniteGrp.{0},
      ∀ E : FiniteGrp.{0}, Nat.card E = 2^a*q → ∃ j, ∀ z,
        ∃ L : Sylow z.val E, Nonempty (L ≃* U j z) := by
  classical
  let C (m : ℕ) := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = m}
  letI (m : ℕ) : Finite (C m) := (classes_finite m).to_subtype
  let T := C (2^a) × ((p : q.primeFactors) → C (p.val ^ q.factorization p))
  letI : Fintype T := Fintype.ofFinite _
  have count : Fintype.card T ≤ g (2^a)*g q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (_ × _) ≤ _
    rw [Nat.card_prod, Nat.card_pi]
    change g (2^a)*(∏ p : q.primeFactors, g (p.val ^ q.factorization p)) ≤ _
    exact Nat.mul_le_mul_left _ ((Finset.prod_finset_coe (fun p => g (p ^ q.factorization p)) q.primeFactors).le.trans (odd_prime_power_product_le q odd))
  let embed (t : T) : Fin (g (2^a)*g q) := Fin.castLE count (Fintype.equivFin T t)
  have inj : Function.Injective embed := (Fin.castLE_injective count).comp (Fintype.equivFin T).injective
  let rep {m : ℕ} (x : C m) : FiniteGrp.{0} := x.property.choose
  let decode (t : T) (z : (2^a*q).primeFactors) : FiniteGrp.{0} :=
    if z.val=2 then rep t.1 else if h : z.val ∈ q.primeFactors then rep (t.2 ⟨z.val,h⟩) else FiniteGrp.of PUnit
  let U (j : Fin (g (2^a)*g q)) := if h : ∃ t, embed t=j then decode h.choose else fun _ => FiniteGrp.of PUnit
  have lookup (t : T) : U (embed t) = decode t := by
    let h : ∃ x, embed x=embed t := ⟨t,rfl⟩
    change (if h : ∃ x, embed x=embed t then decode h.choose else _) = _
    rw [dif_pos h,inj h.choose_spec]
  refine ⟨U,fun E size => ?_⟩
  let L (p : ℕ) : Sylow p E := default
  let group (p : ℕ) := FiniteGrp.of (L p).toSubgroup
  have order (p : ℕ) (hp : p.Prime) : Nat.card (group p) = p^(2^a*q).factorization p := by
    let _ : Fact p.Prime := ⟨hp⟩
    change Nat.card (L p).toSubgroup = _
    rw [Sylow.card_eq_multiplicity,size]
  let entry (p d : ℕ) (hp : p.Prime) (h : (2^a*q).factorization p = d) : C (p^d) :=
    ⟨Quotient.mk _ (group p),group p,h ▸ order p hp,rfl⟩
  have realize (p d : ℕ) (hp : p.Prime) (h : (2^a*q).factorization p = d) :
      Nonempty (L p ≃* rep (entry p d hp h)) := by
    have eq : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep (entry p d hp h)) =
        Quotient.mk _ (group p) := (entry p d hp h).property.choose_spec.2
    exact nonempty_mulEquiv_of_iso (Quotient.exact eq.symm).some
  have fac (p : ℕ) : (2^a*q).factorization p = (2^a).factorization p + q.factorization p := by
    rw [Nat.factorization_mul (by positivity) odd.pos.ne']; rfl
  have two : (2^a*q).factorization 2 = a := by
    rw [fac,Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat,add_zero]
  have odd_pos (p : q.primeFactors) : (2^a*q).factorization p = q.factorization p := by
    have ne : (2 : ℕ) ≠ p.val := fun h => odd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors p.2)
    simp [fac,Nat.factorization_pow,Nat.prime_two.factorization, Ne.symm ne]
  let t : T := ⟨entry 2 a Nat.prime_two two, fun p => entry p (q.factorization p)
    (Nat.prime_of_mem_primeFactors p.2) (odd_pos p)⟩
  refine ⟨embed t, ?_⟩
  rintro ⟨p,hp⟩
  refine ⟨L p,?_⟩
  rw [lookup]
  by_cases h2 : p=2
  · subst p
    have eq : decode t ⟨2,hp⟩ = rep t.1 := if_pos rfl
    rw [eq]
    exact realize 2 a Nat.prime_two two
  · have zp := Nat.prime_of_mem_primeFactors hp
    have zd : p ∣ q := by
      rcases zp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp (zp.dvd_of_dvd_pow h))).elim
      · exact h
    have hz := Nat.mem_primeFactors.mpr ⟨zp,zd,odd.pos.ne'⟩
    have eq : decode t ⟨p,hp⟩ = rep (t.2 ⟨p,hz⟩) := (if_neg h2).trans (dif_pos hz)
    rw [eq]
    exact realize p (q.factorization p) zp (odd_pos ⟨p,hz⟩)

end Erdos1160.SylowProduct

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R2.H3 := Erdos1160.SylowProduct.bounded_profile_cover
