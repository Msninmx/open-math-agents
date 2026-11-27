import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel

/-! Pyber, “Enumerating finite groups of given order”, Ann. of Math. 137
(1993), 203–220, Lemma 5.1. The proof below handles arbitrary finite abelian
kernels and arbitrary actions. It proves Gaschütz's Sylow detection by
explicit cocycle transfer, then counts the two end maps in each marked
Sylow extension by evaluating them on polycyclic generators.

The section-equivalence argument and conjugation identity are from
@ahmeterdempmk, open-math-agents PR #5770. The polycyclic data and their
normal-form bijection are from @gertjanvdgoot, open-math-agents PR #6695, the H1 proof of
Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1. Only the portions of
those proofs used in the marked extension count are included here. -/

namespace ErdosSylowExtensionCount

namespace OMA.PC

instance instNeZeroOfFactPrime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- A central series `G = S 0 ≥ S 1 ≥ ... ≥ S n = ⊥` with `|S k| = p^(n-k)`, together with
chosen elements `a k ∈ S k \ S (k+1)` whose `p`-th power lies in `S (k+1)`. -/
structure PCData (p n : ℕ) (G : Type*) [Group G] where
  S : ℕ → Subgroup G
  a : ℕ → G
  S_zero : S 0 = ⊤
  S_anti : ∀ k, S (k + 1) ≤ S k
  card_S : ∀ k ≤ n, Nat.card (S k) = p ^ (n - k)
  a_mem : ∀ k, a k ∈ S k
  a_not_mem : ∀ k < n, a k ∉ S (k + 1)
  pow_mem : ∀ k, a k ^ p ∈ S (k + 1)
  central : ∀ k, ∀ g : G, ∀ x ∈ S k, g * x * g⁻¹ * x⁻¹ ∈ S (k + 1)

variable {p n : ℕ} {G : Type*} [Group G] {H : Type*} [Group H]

/- ## M1: existence -/

/-- Every group of order `p^n` carries pc data. -/
theorem exists_pcData [Fact p.Prime] [Finite G] (hG : Nat.card G = p ^ n) :
    Nonempty (PCData p n G) := by
  have hp : p.Prime := Fact.out
  induction n generalizing G with
  | zero =>
    exact ⟨{
      S := fun _ => ⊤
      a := fun _ => 1
      S_zero := rfl
      S_anti := fun _ => le_rfl
      card_S := fun k hk => by simp [hG]
      a_mem := fun _ => Subgroup.mem_top _
      a_not_mem := fun k hk => absurd hk (by omega)
      pow_mem := fun _ => Subgroup.mem_top _
      central := fun _ _ _ _ => Subgroup.mem_top _ }⟩
  | succ n ih =>
    -- a central element of order p
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hG (Nat.succ_pos n)
    have hdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hk]; exact dvd_pow_self p hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    rw [Subgroup.orderOf_mk] at hz
    set Z : Subgroup G := Subgroup.zpowers z with hZdef
    have hZc : Z ≤ Subgroup.center G := (Subgroup.zpowers_le).2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = p := by rw [hZdef, Nat.card_zpowers, hz]
    have hQ : Nat.card (G ⧸ Z) = p ^ n := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hG, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right hp.pos h).symm
    obtain ⟨dQ⟩ := ih hQ
    have hz1 : z ≠ 1 := by
      intro h; rw [h, orderOf_one] at hz; exact hp.one_lt.ne hz
    have hzZ : z ∈ Z := Subgroup.mem_zpowers z
    have hmk : ∀ x : G, (QuotientGroup.mk' Z x) = (x : G ⧸ Z) := fun _ => rfl
    have cardC : ∀ H : Subgroup (G ⧸ Z),
        Nat.card (H.comap (QuotientGroup.mk' Z)) = p * Nat.card H := by
      intro H
      rw [← hZcard]
      exact QuotientGroup.card_preimage_mk Z (H : Set (G ⧸ Z))
    have hSn : dQ.S n = ⊥ := by
      rw [← Subgroup.card_eq_one, dQ.card_S n le_rfl, Nat.sub_self, pow_zero]
    classical
    refine ⟨{
      S := fun k => if k ≤ n then (dQ.S k).comap (QuotientGroup.mk' Z) else ⊥
      a := fun k => if k < n then (dQ.a k).out else if k = n then z else 1
      S_zero := ?_, S_anti := ?_, card_S := ?_, a_mem := ?_, a_not_mem := ?_,
      pow_mem := ?_, central := ?_ }⟩
    · simp [dQ.S_zero]
    · intro k
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega]
        exact Subgroup.comap_mono (dQ.S_anti k)
      · simp only [h1, if_false]; exact bot_le
    · intro k hk
      by_cases h1 : k ≤ n
      · simp only [h1, if_true]
        rw [cardC, dQ.card_S k h1, ← pow_succ']
        congr 1; omega
      · simp only [h1, if_false, Subgroup.card_bot]
        rw [show n + 1 - k = 0 by omega, pow_zero]
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, le_rfl, Subgroup.mem_comap, hSn]
          exact (QuotientGroup.eq_one_iff z).2 hzZ
        · simp only [h1, h2, if_false, show ¬ k ≤ n by omega]
          exact Subgroup.one_mem _
    · intro k hk
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_not_mem k h1
      · have h2 : k = n := by omega
        subst h2
        simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
          Subgroup.mem_bot]
        exact hz1
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk]
        rw [QuotientGroup.mk_pow, QuotientGroup.out_eq']
        exact dQ.pow_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
            Subgroup.mem_bot]
          rw [← hz]; exact pow_orderOf_eq_one z
        · simp only [h1, h2, if_false, show ¬ k + 1 ≤ n by omega, one_pow]
          exact Subgroup.one_mem _
    · intro k g x hx
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap] at hx ⊢
        simpa only [map_mul, map_inv] using dQ.central k _ _ hx
      · simp only [h1, if_false, Subgroup.mem_bot]
        have hxZ : x ∈ Z := by
          by_cases h2 : k ≤ n
          · have h3 : k = n := by omega
            subst h3
            simp only [h2, if_true, Subgroup.mem_comap, hSn, Subgroup.mem_bot, hmk] at hx
            exact (QuotientGroup.eq_one_iff x).1 hx
          · simp only [h2, if_false, Subgroup.mem_bot] at hx
            rw [hx]; exact Subgroup.one_mem _
        have hxc : x ∈ Subgroup.center G := hZc hxZ
        rw [Subgroup.mem_center_iff.1 hxc g]
        group

/- ## M2: normal forms -/

/-- The normal-form product `a 0 ^ e 0 * a 1 ^ e 1 * ... * a (n-1) ^ e (n-1)`. -/
def nf (d : PCData p n G) (e : Fin n → Fin p) : G :=
  (List.ofFn fun i : Fin n => d.a i ^ (e i : ℕ)).prod

lemma S_le (d : PCData p n G) {i j : ℕ} (h : i ≤ j) : d.S j ≤ d.S i :=
  antitone_nat_of_succ_le d.S_anti h

lemma nf_mem_of_zero [Fact p.Prime] (d : PCData p n G) {k : ℕ} (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) : nf d e ∈ d.S k := by
  unfold nf
  apply Subgroup.list_prod_mem
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  by_cases hi : i.val < k
  · simp [he i hi]
  · exact Subgroup.pow_mem _ (S_le d (not_lt.mp hi) (d.a_mem i)) _

lemma dvd_of_pow_mem [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {m : ℕ}
    (hm : d.a k ^ m ∈ d.S (k + 1)) : p ∣ m := by
  have hp : p.Prime := Fact.out
  by_contra h
  have hc : Nat.Coprime m p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  apply d.a_not_mem k hk
  have hg := Nat.gcd_eq_gcd_ab m p
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  have : d.a k = (d.a k ^ m) ^ (Nat.gcdA m p) * (d.a k ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast, ← zpow_natCast (d.a k) p, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg,
      zpow_one]
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm _) (Subgroup.zpow_mem _ (d.pow_mem k) _)

lemma pow_mul_inj_aux [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h12 : e₁ ≤ e₂) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h12
  rw [pow_add, mul_assoc, mul_right_inj] at h
  have hmem : d.a k ^ c ∈ d.S (k + 1) := by
    have : d.a k ^ c = y₁ * y₂⁻¹ := by rw [h]; group
    rw [this]; exact Subgroup.mul_mem _ hy₁ (Subgroup.inv_mem _ hy₂)
  have := dvd_of_pow_mem d hk hmem
  have hc : c = 0 := Nat.eq_zero_of_dvd_of_lt this (by omega)
  omega

lemma pow_mul_inj [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h1 : e₁ < p) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  rcases le_total e₁ e₂ with h12 | h12
  · exact pow_mul_inj_aux d hk h12 h2 hy₁ hy₂ h
  · exact (pow_mul_inj_aux d hk h12 h1 hy₂ hy₁ h.symm).symm

lemma update_zero_below [Fact p.Prime] {k : ℕ} (hk : k < n) (f : Fin n → Fin p)
    (hf : ∀ i : Fin n, i.val < k → f i = 0) :
    ∀ i : Fin n, i.val < k + 1 → Function.update f ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases hik : i = ⟨k, hk⟩
  · subst hik; simp
  · rw [Function.update_of_ne hik]
    exact hf i (by
      have : i.val ≠ k := fun h' => hik (Fin.ext h')
      omega)

lemma nf_split' [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  have hnat : (Fin.natAdd k (0 : Fin (m + 1))) = ⟨k, hk⟩ := Fin.ext (by simp)
  have h1 : ∀ f : Fin (k + (m + 1)) → Fin p, (∀ i : Fin (k + (m + 1)), i.val < k → f i = 0) →
      (List.ofFn fun i : Fin k =>
        d.a ↑(i.castLE (Nat.le_add_right k (m + 1))) ^
          (f (i.castLE (Nat.le_add_right k (m + 1))) : ℕ)).prod = 1 := by
    intro f hf
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hf (i.castLE (Nat.le_add_right k (m + 1))) i.isLt]
  unfold nf
  rw [List.ofFn_add (n := k) (m := m + 1), List.ofFn_add (n := k) (m := m + 1), List.prod_append, List.prod_append, h1 e he,
    h1 _ (fun i hi => update_zero_below hk e he i (by omega)), one_mul, one_mul,
    List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hnat]
  simp only [Function.update_self, Fin.val_zero, pow_zero, one_mul]
  congr 2
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this

lemma nf_injective_aux [Fact p.Prime] (d : PCData p n G) :
    ∀ j k : ℕ, j + k = n → ∀ e e' : Fin n → Fin p, (∀ i : Fin n, i.val < k → e i = 0) →
      (∀ i : Fin n, i.val < k → e' i = 0) → nf d e = nf d e' → e = e' := by
  intro j
  induction j with
  | zero =>
    intro k hk e e' he he' _
    funext i
    rw [he i (by omega), he' i (by omega)]
  | succ j ih =>
    intro k hjk e e' he he' h
    have hk : k < n := by omega
    rw [nf_split' d hk e he, nf_split' d hk e' he'] at h
    have hu := fun f hf => update_zero_below (p := p) hk f hf
    have hek := pow_mul_inj d hk (e ⟨k, hk⟩).isLt (e' ⟨k, hk⟩).isLt
      (nf_mem_of_zero d _ (hu e he)) (nf_mem_of_zero d _ (hu e' he')) h
    rw [hek, mul_right_inj] at h
    have hupd := ih (k + 1) (by omega) _ _ (hu e he) (hu e' he') h
    funext i
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; exact Fin.ext hek
    · have := congrFun hupd i
      rwa [Function.update_of_ne hik, Function.update_of_ne hik] at this

theorem nf_bijective [Fact p.Prime] [Finite G] (d : PCData p n G) :
    Function.Bijective (nf d) := by
  refine Function.Injective.bijective_of_nat_card_le
    (fun e e' h => nf_injective_aux d n 0 (by omega) e e' (by simp) (by simp) h) ?_
  have := d.card_S 0 (Nat.zero_le _)
  rw [d.S_zero, Subgroup.card_top] at this
  rw [this]
  simp

end OMA.PC

namespace Erdos1160FactorSets

/-- Conjugating by the image of `n` acts on the kernel as the inner automorphism of `n`. -/
theorem conjAct_inl {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (n : N) : S.conjAct (S.inl n) = MulAut.conj n := by
  refine MulEquiv.ext fun x => ?_
  apply S.inl_injective
  rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul S.inl, map_mul S.inl,
    map_inv S.inl]

/-- Two extensions of `G` by `N` with sections inducing the same automorphisms of `N` and the
same factor set are equivalent. -/
theorem equiv_of_factor {N G E E' : Type*} [Group N] [Group G] [Group E] [Group E']
    (S : GroupExtension N E G) (S' : GroupExtension N E' G) (s : G → E) (s' : G → E')
    (hs : ∀ g, S.rightHom (s g) = g) (hs' : ∀ g, S'.rightHom (s' g) = g)
    (hc : ∀ g, S.conjAct (s g) = S'.conjAct (s' g)) (f : G → G → N)
    (hf : ∀ a b, S.inl (f a b) = s a * s b * (s (a * b))⁻¹)
    (hf' : ∀ a b, S'.inl (f a b) = s' a * s' b * (s' (a * b))⁻¹) :
    Nonempty (S.Equiv S') := by
  have hmem : ∀ x : E, ∃ n : N, S.inl n = x * (s (S.rightHom x))⁻¹ := by
    intro x
    have hx : x * (s (S.rightHom x))⁻¹ ∈ S.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul S.rightHom, map_inv S.rightHom, hs, mul_inv_cancel]
    rw [← S.range_inl_eq_ker_rightHom] at hx
    exact MonoidHom.mem_range.mp hx
  choose ν hν using hmem
  have key : ∀ x y : E, ν (x * y) =
      ν x * S.conjAct (s (S.rightHom x)) (ν y) * f (S.rightHom x) (S.rightHom y) := by
    intro x y
    apply S.inl_injective
    rw [map_mul S.inl, map_mul S.inl, hν (x * y), hν x, hf, S.inl_conjAct_comm, hν y,
      map_mul S.rightHom]
    group
  have hψ : ∀ x y : E, S'.inl (ν (x * y)) * s' (S.rightHom (x * y)) =
      S'.inl (ν x) * s' (S.rightHom x) * (S'.inl (ν y) * s' (S.rightHom y)) := by
    intro x y
    rw [key x y, map_mul S.rightHom, map_mul S'.inl, map_mul S'.inl, hc, S'.inl_conjAct_comm,
      hf']
    group
  have e1 : S.inl (f 1 1) = s 1 := by
    rw [hf, mul_one (1 : G), mul_inv_cancel_right]
  have e1' : S'.inl (f 1 1) = s' 1 := by
    rw [hf', mul_one (1 : G), mul_inv_cancel_right]
  refine ⟨GroupExtension.Equiv.ofMonoidHom
    (MonoidHom.mk' (fun x => S'.inl (ν x) * s' (S.rightHom x)) hψ) ?_ ?_⟩
  · refine MonoidHom.ext fun n => ?_
    show S'.inl (ν (S.inl n)) * s' (S.rightHom (S.inl n)) = S'.inl n
    have e2 : ν (S.inl n) = n * (f 1 1)⁻¹ := by
      apply S.inl_injective
      rw [hν, S.rightHom_inl, map_mul S.inl, map_inv S.inl, e1]
    rw [e2, S.rightHom_inl, map_mul S'.inl, map_inv S'.inl, e1', inv_mul_cancel_right]
  · refine MonoidHom.ext fun x => ?_
    show S'.rightHom (S'.inl (ν x) * s' (S.rightHom x)) = S.rightHom x
    rw [map_mul S'.rightHom, S'.rightHom_inl, one_mul, hs']

end Erdos1160FactorSets

/- The local counting step of Pyber, Lemma 5.1. Fix the abstract middle
group of a short exact sequence of finite p-groups. Evaluations on
polycyclic generators determine both end maps. -/

namespace Erdos1160.LocalExtensionMultiplicity

open OMA.PC

variable {p : ℕ} [Fact p.Prime]

/-- A homomorphism from a group of order `p ^ a` is determined by the
images of the `a` generators in a polycyclic normal form. -/
theorem hom_card_le {a : ℕ} {S T : Type*} [Group S] [Group T] [Finite S] [Finite T]
    (order : Nat.card S = p ^ a) : Nat.card (S →* T) ≤ Nat.card T ^ a := by
  classical
  let d := (exists_pcData order).some
  let evaluation (f : S →* T) (i : Fin a) := f (d.a i)
  have inj : Function.Injective evaluation := by
    intro f g h
    ext s
    obtain ⟨e, rfl⟩ := (nf_bijective d).surjective s
    have hg (i : Fin a) : f (d.a i) = g (d.a i) := congrFun h i
    simp only [nf, map_list_prod, List.map_ofFn, Function.comp_def, map_pow, hg]
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective evaluation inj

variable {K P Q : Type*} [Group K] [Group P] [Group Q]

/-- Move the middle term to a prescribed isomorphic group while leaving
the kernel and quotient labels fixed. -/
def transport {E : Type*} [Group E] (s : GroupExtension K E Q) (e : E ≃* P) :
    GroupExtension K P Q where
  inl := e.toMonoidHom.comp s.inl
  rightHom := s.rightHom.comp e.symm.toMonoidHom
  inl_injective := e.injective.comp s.inl_injective
  rightHom_surjective := s.rightHom_surjective.comp e.symm.surjective
  range_inl_eq_ker_rightHom := by
    ext x
    change (∃ k, e (s.inl k) = x) ↔ s.rightHom (e.symm x) = 1
    rw [← MonoidHom.mem_ker, ← s.range_inl_eq_ker_rightHom]
    exact exists_congr fun k => e.toEquiv.eq_symm_apply.symm

def transportEquiv {E : Type*} [Group E] (s : GroupExtension K E Q) (e : E ≃* P) :
    s.Equiv (transport s e) where
  toMulEquiv := e
  inl_comm := rfl
  rightHom_comm := by funext x; change s.rightHom (e.symm (e x)) = s.rightHom x; simp

private theorem end_maps_injective : Function.Injective
    (fun s : GroupExtension K P Q => (s.inl, s.rightHom)) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

private instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

instance [Finite K] [Finite P] [Finite Q] : Finite (GroupExtension K P Q) :=
  Finite.of_injective _ end_maps_injective

/-- If the kernel and quotient have orders `p^b` and `p^c`, the number
of exact sequences with the prescribed middle group is at most `p^(a²)`,
where the order of the middle group is `p^a`. -/
theorem end_map_count [Finite K] [Finite P] [Finite Q] {a b c : ℕ}
    (hK : Nat.card K = p ^ b) (hP : Nat.card P = p ^ a) (hQ : Nat.card Q = p ^ c)
    (total : b + c = a) : Nat.card (GroupExtension K P Q) ≤ p ^ (a ^ 2) := by
  calc
    _ ≤ Nat.card ((K →* P) × (P →* Q)) :=
      Nat.card_le_card_of_injective _ end_maps_injective
    _ = Nat.card (K →* P) * Nat.card (P →* Q) := Nat.card_prod _ _
    _ ≤ Nat.card P ^ b * Nat.card Q ^ a :=
      Nat.mul_le_mul (hom_card_le hK) (hom_card_le hP)
    _ = _ := by rw [hP, hQ, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm c, ← Nat.mul_add, total, pow_two]

theorem end_map_count_of_orders [Finite K] [Finite P] [Finite Q] {a b c : ℕ}
    (hK : Nat.card K = p ^ b) (hP : Nat.card P = p ^ a) (hQ : Nat.card Q = p ^ c) :
    Nat.card (GroupExtension K P Q) ≤ p ^ (a ^ 2) := by
  classical
  by_cases nonempty : Nonempty (GroupExtension K P Q)
  · let t := nonempty.some
    have orders : Nat.card P = Nat.card Q * Nat.card K := by
      rw [t.inl.range.card_eq_card_quotient_mul_card_subgroup]
      rw [Nat.card_congr t.quotientRangeInlEquivRight.toEquiv,
        ← Nat.card_congr (MonoidHom.ofInjective t.inl_injective).toEquiv]
    rw [hP, hQ, hK, ← pow_add] at orders
    have total : b + c = a := by
      rw [Nat.add_comm]
      exact (Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt orders).symm
    exact end_map_count hK hP hQ total
  · have := not_nonempty_iff.mp nonempty
    simp

end Erdos1160.LocalExtensionMultiplicity

/- Restriction in degree two to a subgroup of index coprime to the module order. -/

open Finset
namespace Erdos1160.Cohomology

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

def isCocycle (c : G → G → A) : Prop :=
  ∀ g h k, c g h + c (g*h) k = g • c h k + c g (h*k)

def coboundary (d : G → A) (g h : G) : A := g • d h + d g - d (g*h)

private theorem coboundary_cocycle (d : G → A) : isCocycle (coboundary d) := by
  intro g h k
  simp only [coboundary,smul_sub,smul_add,smul_smul,mul_assoc]
  abel

private theorem cocycle_sub {c b : G → G → A} (h : isCocycle c) (hb : isCocycle b) :
    isCocycle (fun g k => c g k - b g k) := by
  intro g k l
  rw [smul_sub]
  calc
    _ = (c g k+c (g*k) l)-(b g k+b (g*k) l) := by abel_nf; ac_rfl
    _ = _ := by rw [h,hb]; abel_nf; ac_rfl

private theorem extend_cochain (P : Subgroup G) {c : G → G → A} (hc : isCocycle c)
    (u : P → A) (hu : ∀ a b : P, c a b = (a:G) • u b + u a - u (a*b)) :
    ∃ d : G → A, ∀ g (p : P), c g p = coboundary d g p := by
  classical
  let r (g : G) := ((g : G ⧸ P)).out
  let k (g : G) : P := ⟨(r g)⁻¹*g, QuotientGroup.eq.mp (Quotient.out_eq' (g : G ⧸ P))⟩
  have decomp (g : G) : r g * (k g : G) = g := by simp [k]
  have hrep (g : G) (p : P) : r (g*p)=r g :=
    congrArg Quotient.out (QuotientGroup.mk_mul_of_mem g p.property)
  have hk (g : G) (p : P) : k (g*p) = k g * p := by
    apply Subtype.ext
    change (r (g*p))⁻¹*(g*p) = ((r g)⁻¹*g)*p
    rw [hrep,mul_assoc]
  let f (g : G) := r g • u (k g) - c (r g) (k g)
  have hf (g : G) (p : P) : f (g*p) = f g + g • u p - c g p := by
    have hlocal : u (k g * p) = (k g : G) • u p + u (k g) - c (k g) p := by
      rw [hu]; abel
    have hglobal : c (r g) ((k g : G)*p) = c (r g) (k g) + c g p - r g • c (k g) p := by
      have h := hc (r g) (k g) p
      rw [decomp] at h
      rw [h]; abel
    dsimp only [f]
    rw [hrep,hk,hlocal,Subgroup.coe_mul,hglobal,smul_sub,smul_add,smul_smul,decomp]
    abel
  have hone (g : G) : c 1 g = c 1 1 := by
    have h := hc 1 1 g
    simpa only [one_mul,one_smul,add_left_inj,add_right_inj] using h.symm
  let d (g : G) := f g - f 1 + c 1 1
  have hp (p : P) : d p = u p := by
    have h := hf 1 p
    rw [one_mul,one_smul,hone] at h
    dsimp [d]; rw [h]; abel
  refine ⟨d,fun g p=>?_⟩
  rw [coboundary,hp]
  dsimp only [d]
  rw [hf]
  abel


private theorem action_nsmul (g : G) (n : ℕ) (a : A) : g • (n • a) = n • (g • a) := by
  induction n with
  | zero => simp
  | succ n h => simp [succ_nsmul,smul_add,h]

/-- Transfer for an explicit degree-two cocycle whose restriction is a coboundary. -/
theorem index_cocycle_coboundary (P : Subgroup G) [Finite (G ⧸ P)]
    {c : G → G → A} (hc : isCocycle c) (u : P → A)
    (hu : ∀ a b : P, c a b = (a:G) • u b + u a - u (a*b)) :
    ∃ d : G → A, ∀ g h, P.index • c g h = coboundary d g h := by
  classical
  let := Fintype.ofFinite (G ⧸ P)
  obtain ⟨f,hf⟩ := extend_cochain P hc u hu
  let e (g h : G) := c g h - coboundary f g h
  have he : isCocycle e := cocycle_sub hc (coboundary_cocycle f)
  have hzero (g : G) (p : P) : e g p = 0 := sub_eq_zero.mpr (hf g p)
  have hperiod (g : G) {x y : G} (h : (x : G ⧸ P) = y) : e g x = e g y := by
    let p : P := ⟨x⁻¹*y,QuotientGroup.eq.mp h⟩
    have hh := he g x p
    rw [hzero,hzero,smul_zero,add_zero,zero_add] at hh
    simpa [p] using hh
  let F (g : G) (q : G ⧸ P) := e g q.out
  let v (g : G) := ∑ q : G ⧸ P, F g q
  have havg (g h : G) : P.index • e g h + v (g*h) = g • v h + v g := by
    have point (q : G ⧸ P) : e g h + F (g*h) q = g • F h q + F g (h • q) := by
      apply (he g h q.out).trans
      apply congrArg (g • F h q + ·)
      apply hperiod
      calc
        (↑(h*q.out) : G ⧸ P) = h • q := MulAction.Quotient.coe_smul_out P h q
        _ = ↑(h • q).out := (Quotient.out_eq' _).symm
    have total := sum_congr (s₁ := (univ : Finset (G ⧸ P))) rfl (fun q _=>point q)
    simp only [sum_add_distrib,sum_const,card_univ,← Finset.smul_sum] at total
    have perm : (∑ q : G ⧸ P, F g (h • q)) = v g := Equiv.sum_comp (MulAction.toPerm h) (F g)
    rw [perm,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card] at total
    exact total
  refine ⟨fun g=>v g + P.index • f g,fun g h=>?_⟩
  have he' : P.index • e g h = g • v h + v g - v (g*h) := eq_sub_of_add_eq (havg g h)
  change P.index • (c g h - coboundary f g h) = _ at he'
  rw [nsmul_sub] at he'
  have hc' := eq_add_of_sub_eq he'
  rw [hc']
  simp only [coboundary,nsmul_sub,smul_add,action_nsmul]
  abel

end Erdos1160.Cohomology

/- Degree-two cocycles are detected jointly on the Sylow subgroups without
any hypothesis on the coefficients. We use the element order of the cocycle
class in the quotient of all two-cochains by the two-coboundaries. -/

namespace Erdos1160.Cohomology

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

private def coboundaryHom : (G → A) →+ (G → G → A) where
  toFun := coboundary
  map_zero' := by ext; simp [coboundary]
  map_add' x y := by ext; simp only [coboundary,Pi.add_apply,smul_add]; abel

private theorem order_dvd_index (P : Subgroup G) [Finite (G ⧸ P)]
    {c : G → G → A} (hc : isCocycle c) (u : P → A)
    (hu : ∀ x y : P, c x y = (x : G) • u y + u x - u (x*y)) :
    addOrderOf (QuotientAddGroup.mk' (coboundaryHom (G:=G) (A:=A)).range c) ∣ P.index := by
  obtain ⟨f,hf⟩ := index_cocycle_coboundary P hc u hu
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨f,funext fun g=>funext fun h=>(hf g h).symm⟩

/-- Joint detection in degree two on one Sylow subgroup of each prime
dividing the order of the quotient group. -/
theorem coboundary_of_sylow_restrictions [Finite G] {c : G → G → A}
    (hc : isCocycle c)
    (hres : ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ Nat.card G →
      ∃ (P : Sylow p G) (u : P → A),
        ∀ x y : P, c x y = (x : G) • u y + u x - u (x*y)) :
    ∃ d : G → A, ∀ g h, c g h = coboundary d g h := by
  let b := coboundaryHom (G:=G) (A:=A)
  let z := QuotientAddGroup.mk' b.range c
  have hcard : addOrderOf z ∣ Nat.card G := by
    rw [← Subgroup.index_bot]
    apply order_dvd_index (⊥ : Subgroup G) hc (fun _=>c 1 1)
    intro x y
    rw [show (x:G)=1 from x.property,show (y:G)=1 from y.property,one_smul,add_sub_cancel_right]
  have hone : addOrderOf z = 1 := by
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    let _ := Fact.mk hp
    obtain ⟨P,u,hu⟩ := hres p (hpd.trans hcard)
    exact P.not_dvd_index (hpd.trans (order_dvd_index P.toSubgroup hc u hu))
  have hz : z = 0 := AddMonoid.addOrderOf_eq_one_iff.mp hone
  obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff c).mp hz
  exact ⟨u,fun g h=>(congrFun (congrFun hu g) h).symm⟩

theorem cohomologous_of_sylow_restrictions [Finite G] {c b : G → G → A}
    (hc : isCocycle c) (hb : isCocycle b)
    (hres : ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ Nat.card G →
      ∃ (P : Sylow p G) (u : P → A), ∀ x y : P,
        c x y - b x y = (x : G) • u y + u x - u (x*y)) :
    ∃ d : G → A, ∀ g h, c g h - b g h = coboundary d g h := by
  apply coboundary_of_sylow_restrictions (c:=fun g h => c g h - b g h) _ hres
  intro g h k
  rw [smul_sub]
  calc
    _ = (c g h + c (g*h) k) - (b g h + b (g*h) k) := by abel_nf; ac_rfl
    _ = _ := by rw [hc,hb]; abel_nf; ac_rfl

end Erdos1160.Cohomology

/- Factor systems for abelian extensions, including change of section and
restriction to a subgroup of the quotient. The formulas use additive
notation for the kernel and multiplicative notation for both other groups. -/

namespace Erdos1160.ExtensionFactorSystems

variable {A G E E' : Type*} [AddCommGroup A] [Group G] [Group E] [Group E']

variable (S : GroupExtension (Multiplicative A) E G)

def restrict (P : Subgroup G) :
    GroupExtension (Multiplicative A) (P.comap S.rightHom) P where
  inl := S.inl.codRestrict _ (fun x => by change S.rightHom (S.inl x) ∈ P; simp)
  rightHom := (S.rightHom.comp (P.comap S.rightHom).subtype).codRestrict P (fun x => x.property)
  inl_injective := fun _ _ h => S.inl_injective (congrArg Subtype.val h)
  rightHom_surjective := by
    intro x
    obtain ⟨e, he⟩ := S.rightHom_surjective x.val
    exact ⟨⟨e, by change S.rightHom e ∈ P; rw [he]; exact x.property⟩, Subtype.ext he⟩
  range_inl_eq_ker_rightHom := by
    ext x
    change (∃ k, (_ : P.comap S.rightHom) = x) ↔ (_ : P) = 1
    simp only [Subtype.ext_iff, MonoidHom.codRestrict_apply, OneMemClass.coe_one]
    exact SetLike.ext_iff.mp S.range_inl_eq_ker_rightHom x.val

def restrictSection (s : S.Section) (P : Subgroup G) : (restrict S P).Section where
  toFun x := ⟨s x, by change S.rightHom (s _) ∈ P; simp⟩
  rightInverse_rightHom x := Subtype.ext (s.rightHom_section x.val)

variable (s : S.Section)

private theorem exists_factor (g h : G) : ∃ a, S.inl a = s g * s h * (s (g*h))⁻¹ := by
  apply MonoidHom.mem_range.mp
  rw [S.range_inl_eq_ker_rightHom]
  simp [MonoidHom.mem_ker]

noncomputable def factor (g h : G) : A := (exists_factor S s g h).choose.toAdd

theorem inl_factor (g h : G) :
    S.inl (.ofAdd (factor S s g h)) = s g * s h * (s (g*h))⁻¹ :=
  (exists_factor S s g h).choose_spec

theorem restrict_factor (P : Subgroup G) (g h : P) :
    factor (restrict S P) (restrictSection S s P) g h = factor S s g.val h.val := by
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  exact (congrArg Subtype.val (inl_factor (restrict S P) (restrictSection S s P) g h)).trans
    (inl_factor S s g.val h.val).symm

variable [DistribMulAction G A]

/-- The action induced on the kernel by lifts of quotient elements. -/
def induces : Prop :=
  ∀ g a, S.conjAct (s g) (.ofAdd a) = .ofAdd (g • a)

theorem factor_cocycle (action : induces S s) (g h k : G) :
    factor S s g h + factor S s (g*h) k = g • factor S s h k + factor S s g (h*k) := by
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  simp only [ofAdd_add, map_mul]
  rw [← action g _, S.inl_conjAct_comm]
  simp only [inl_factor, mul_assoc g h k]
  group

theorem factor_shift (t : S.Section) (action : induces S s) (u : G → A)
    (hu : ∀ g, t g = S.inl (.ofAdd (u g)) * s g) (g h : G) :
    factor S t g h = factor S s g h + (g • u h + u g - u (g*h)) := by
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  rw [show factor S s g h + (g • u h + u g - u (g*h)) =
    u g + (g • u h) + factor S s g h - u (g*h) by abel]
  simp only [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv]
  rw [inl_factor S t, hu, hu, hu, inl_factor S s, ← action g (u h), S.inl_conjAct_comm]
  group

theorem induces_any_section (t : S.Section) (action : induces S s) : induces S t := by
  intro g a
  obtain ⟨n, hn⟩ := t.exists_eq_inl_mul s g
  rw [hn, map_mul, MulAut.mul_apply, Erdos1160FactorSets.conjAct_inl,
    MulAut.conj_apply, mul_comm n, mul_inv_cancel_right, action]

theorem restrict_induces (P : Subgroup G) (action : induces S s) :
    induces (restrict S P) (restrictSection S s P) := by
  intro g a
  apply (restrict S P).inl_injective
  apply Subtype.ext
  rw [GroupExtension.inl_conjAct_comm]
  change s g.val * S.inl (.ofAdd a) * (s g.val)⁻¹ = S.inl (.ofAdd (g.val • a))
  exact (S.inl_conjAct_comm (e := s g.val) (n := .ofAdd a)).symm.trans
      (congrArg S.inl (action g.val a))

variable (T : GroupExtension (Multiplicative A) E' G) (t : T.Section)

/-- A global coboundary between the two factor systems gives a commuting
isomorphism of extensions. -/
theorem equivalent_of_coboundary (hs : induces S s) (ht : induces T t)
    (u : G → A) (hu : ∀ g h, factor S s g h - factor T t g h =
      g • u h + u g - u (g*h)) : Nonempty (S.Equiv T) := by
  let t' : T.Section := ⟨fun g => T.inl (.ofAdd (u g)) * t g, fun g => by
    simp⟩
  have hfac g h : factor S s g h = factor T t' g h := by
    rw [factor_shift T t t' ht u (fun _ => rfl), ← hu]; abel
  apply Erdos1160FactorSets.equiv_of_factor S T s t' s.rightHom_section t'.rightHom_section
    _ (fun g h => .ofAdd (factor S s g h)) (inl_factor S s)
  · intro g h
    rw [hfac, inl_factor]
  · intro g
    ext a
    exact (hs g a.toAdd).trans ((induces_any_section T t t' ht) g a.toAdd).symm

end Erdos1160.ExtensionFactorSystems

/- Matching extensions of Sylow subgroups detect the extension class of
an arbitrary abelian kernel. The two maps into each ambient extension send
the local kernel and quotient maps to the specified ambient maps. -/

namespace Erdos1160.ExtensionFactorSystems

variable {A G E E' K L L' : Type*} [AddCommGroup A] [Group G] [Group E] [Group E']
  [Group K] [Group L] [Group L']
variable (S : GroupExtension (Multiplicative A) E G) (P : Subgroup G)
  (U : GroupExtension K L P) (j : L →* E)
  (hj : ∀ x, S.rightHom (j x) = (U.rightHom x : G))

private def localSection (u : U.Section) : (restrict S P).Section where
  toFun g := ⟨j (u g), by
    change S.rightHom (j (u g)) ∈ P
    rw [hj,u.rightHom_section]
    exact g.property⟩
  rightInverse_rightHom g := Subtype.ext (by
    change S.rightHom (j (u g)) = g
    rw [hj,u.rightHom_section])

private theorem localFactor (k : K →* Multiplicative A) (hj' : ∀ z, j (U.inl z) = S.inl (k z))
    (u : U.Section) (g h : P) (a : K) (ha : U.inl a = u g * u h * (u (g*h))⁻¹) :
    factor (restrict S P) (localSection S P U j hj u) g h = (k a).toAdd := by
  apply Multiplicative.ofAdd.injective
  apply S.inl_injective
  have hf := congrArg Subtype.val (inl_factor (restrict S P) (localSection S P U j hj u) g h)
  change S.inl _ = j (u g) * j (u h) * (j (u (g*h)))⁻¹ at hf
  change S.inl _ = S.inl (k a)
  rw [hf,← hj',ha,map_mul j,map_mul j,map_inv j]

private theorem equal_localFactors
    (T : GroupExtension (Multiplicative A) E' G) (V : GroupExtension K L' P) (j' : L' →* E')
    (hjT : ∀ x, T.rightHom (j' x) = (V.rightHom x : G)) (k : K →* Multiplicative A)
    (hiS : ∀ z, j (U.inl z) = S.inl (k z)) (hiT : ∀ z, j' (V.inl z) = T.inl (k z))
    (e : U.Equiv V) (u : U.Section) (g h : P) :
    factor (restrict S P) (localSection S P U j hj u) g h =
    factor (restrict T P) (localSection T P V j' hjT (u.equivComp e)) g h := by
  have hh : u g * u h * (u (g*h))⁻¹ ∈ U.inl.range := by
    rw [U.range_inl_eq_ker_rightHom]
    simp [MonoidHom.mem_ker]
  obtain ⟨a,ha⟩ := hh
  rw [localFactor S P U j hj k hiS u g h a ha]
  symm
  apply localFactor T P V j' hjT k hiT _ g h a
  change V.inl a = e (u g) * e (u h) * (e (u (g*h)))⁻¹
  rw [← e.map_inl,ha,map_mul e,map_mul e,map_inv e]

variable [DistribMulAction G A]

include hj

/-- A commuting equivalence of the local sequences gives a coboundary between
the ambient factor systems on their common quotient subgroup. -/
theorem difference_of_local_equiv (s : S.Section) (hs : induces S s)
    (T : GroupExtension (Multiplicative A) E' G) (t : T.Section) (ht : induces T t)
    (V : GroupExtension K L' P) (j' : L' →* E')
    (hjT : ∀ x, T.rightHom (j' x) = (V.rightHom x : G)) (k : K →* Multiplicative A)
    (hiS : ∀ z, j (U.inl z) = S.inl (k z)) (hiT : ∀ z, j' (V.inl z) = T.inl (k z))
    (e : U.Equiv V) :
    ∃ d : P → A, ∀ g h : P, factor S s g.val h.val - factor T t g.val h.val =
      g.val • d h + d g - d (g*h) := by
  let u := U.surjInvRightHom
  let s' := localSection S P U j hj u
  let t' := localSection T P V j' hjT (u.equivComp e)
  let s₀ := restrictSection S s P
  let t₀ := restrictSection T t P
  choose a ha using fun g => s'.exists_eq_inl_mul s₀ g
  choose b hb using fun g => t'.exists_eq_inl_mul t₀ g
  refine ⟨fun g => (b g).toAdd - (a g).toAdd,fun g h => ?_⟩
  have hcomp := equal_localFactors S P U j hj T V j' hjT k hiS hiT e u g h
  change factor (restrict S P) s' g h = factor (restrict T P) t' g h at hcomp
  rw [factor_shift (restrict S P) s₀ s' (restrict_induces S s P hs) (fun g => (a g).toAdd) ha,
      factor_shift (restrict T P) t₀ t' (restrict_induces T t P ht) (fun g => (b g).toAdd) hb] at hcomp
  rw [← restrict_factor S s P,← restrict_factor T t P]
  change factor (restrict S P) s₀ g h - factor (restrict T P) t₀ g h = _
  change factor (restrict S P) s₀ g h + (g.val • _ + _ - _) =
    factor (restrict T P) t₀ g h + (g.val • _ + _ - _) at hcomp
  rw [smul_sub]
  rw [eq_sub_of_add_eq hcomp]
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  abel_nf

end Erdos1160.ExtensionFactorSystems

/- Restrict an extension with abelian kernel simultaneously to Sylow
subgroups of its three terms, keeping the inclusion and projection labels. -/

namespace Erdos1160.SylowExtensionSequences

variable {A G E : Type*} [AddCommGroup A] [Finite A] [Group G] [Group E]
variable {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative A) E G)
variable (K : Sylow p (Multiplicative A)) (L : Sylow p E)

theorem preimage_kernel_sylow : L.toSubgroup.comap S.inl = K.toSubgroup := by
  have characteristic := K.characteristic_of_normal (inferInstance : K.toSubgroup.Normal)
  have image_normal : (K.toSubgroup.map S.inl).Normal := by
    constructor
    rintro _ ⟨k, hk, rfl⟩ g
    exact ⟨S.conjAct g k,
      (SetLike.ext_iff.mp (characteristic.fixed (S.conjAct g)) k).mpr hk,
      S.inl_conjAct_comm⟩
  have inclusion := (K.isPGroup'.map S.inl).le_sylow_of_normal L
  exact K.is_maximal' (L.isPGroup'.comap_of_injective S.inl S.inl_injective)
    (Subgroup.map_le_iff_le_comap.mp inclusion)

variable (P : Sylow p G) (image_eq : L.toSubgroup.map S.rightHom = P.toSubgroup)

def localSequence : GroupExtension K L P where
  inl := (S.inl.comp K.toSubgroup.subtype).codRestrict L.toSubgroup (fun x => by
    change x.val ∈ L.toSubgroup.comap S.inl
    rw [preimage_kernel_sylow S K L]
    exact x.property)
  rightHom := (S.rightHom.comp L.toSubgroup.subtype).codRestrict P.toSubgroup
    (fun x => image_eq ▸ Subgroup.mem_map_of_mem S.rightHom x.property)
  inl_injective := fun _ _ h => Subtype.ext (S.inl_injective (congrArg Subtype.val h))
  rightHom_surjective := by
    intro q
    have hq : q.val ∈ L.toSubgroup.map S.rightHom := image_eq.symm ▸ q.property
    obtain ⟨l, hl, he⟩ := hq
    exact ⟨⟨l, hl⟩, Subtype.ext he⟩
  range_inl_eq_ker_rightHom := by
    ext l
    constructor
    · rintro ⟨k, rfl⟩
      apply Subtype.ext
      exact S.rightHom_inl k.val
    · intro hl
      have hker : l.val ∈ S.rightHom.ker := congrArg Subtype.val hl
      rw [← S.range_inl_eq_ker_rightHom] at hker
      obtain ⟨k, hk⟩ := hker
      have hmem : k ∈ L.toSubgroup.comap S.inl := by
        change S.inl k ∈ L.toSubgroup
        rw [hk]
        exact l.property
      rw [preimage_kernel_sylow S K L] at hmem
      exact ⟨⟨k, hmem⟩, Subtype.ext hk⟩

end Erdos1160.SylowExtensionSequences

/- A finite group's extensions by an arbitrary finite abelian kernel with
fixed action are distinguished by their marked Sylow extensions.
The cohomological assertion is Gaschütz's theorem as used in Section 5 of
L. Pyber, “Enumerating finite groups of given order” (1993). -/

namespace Erdos1160.ExtensionFactorSystems

open Erdos1160.SylowExtensionSequences

variable {A G E E' : Type*} [AddCommGroup A] [Finite A] [Group G] [Finite G]
  [Group E] [Group E'] [DistribMulAction G A]

theorem equivalent_of_sylow_sequences
    (S : GroupExtension (Multiplicative A) E G) (s : S.Section) (hs : induces S s)
    (T : GroupExtension (Multiplicative A) E' G) (t : T.Section) (ht : induces T t)
    (hmatch : ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ Nat.card G →
      ∃ (K : Sylow p (Multiplicative A)) (P : Sylow p G) (L : Sylow p E) (M : Sylow p E')
        (hL : L.toSubgroup.map S.rightHom = P.toSubgroup)
        (hM : M.toSubgroup.map T.rightHom = P.toSubgroup),
        Nonempty ((localSequence S K L P hL).Equiv (localSequence T K M P hM))) :
    Nonempty (S.Equiv T) := by
  obtain ⟨u,hu⟩ := Cohomology.cohomologous_of_sylow_restrictions
    (factor_cocycle S s hs) (factor_cocycle T t ht) (by
      intro p hp hpG
      obtain ⟨K,P,L,M,hL,hM,⟨e⟩⟩ := hmatch p hpG
      refine ⟨P,?_⟩
      exact difference_of_local_equiv S P.toSubgroup (localSequence S K L P hL)
        L.toSubgroup.subtype (fun _ => rfl) s hs T t ht (localSequence T K M P hM)
        M.toSubgroup.subtype (fun _ => rfl) K.toSubgroup.subtype (fun _ => rfl) (fun _ => rfl) e)
  exact equivalent_of_coboundary S s T t hs ht u hu

end Erdos1160.ExtensionFactorSystems

/- Pyber, Lemma 5.1, for arbitrary finite abelian kernels. Fix the two end
groups, their action, and the Sylow isomorphism types of the middle groups.
A commuting equivalence on each marked Sylow sequence gives a coboundary
on each Sylow of the quotient. Joint detection makes that coboundary global.
The end maps on a group of order p^a require at most p^(a²) choices. -/

namespace Erdos1160.AbelianExtensionMultiplicity

open ExtensionFactorSystems LocalExtensionMultiplicity SylowExtensionSequences

theorem fixed_action_product_bound
    {A G : Type*} [AddCommGroup A] [Finite A] [Group G] [Finite G] [DistribMulAction G A]
    {n : ℕ} (hn : n ≠ 0) {U : n.primeFactors → Type*}
    [∀ z, Group (U z)] [∀ z, Finite (U z)]
    (sizes : ∀ z, Nat.card (U z) = z.val ^ n.factorization z.val)
    {ι : Type*} {E : ι → Type*} [∀ i, Group (E i)] [∀ i, Finite (E i)]
    (order : ∀ i, Nat.card (E i) = n)
    (S : ∀ i, GroupExtension (Multiplicative A) (E i) G)
    (action : ∀ i, induces (S i) (S i).surjInvRightHom)
    (prescribed : ∀ i (z : n.primeFactors), ∃ L : Sylow z.val (E i), Nonempty (L ≃* U z))
    (distinct : ∀ i j, Nonempty ((S i).Equiv (S j)) → i = j) :
    Nat.card ι ≤ ∏ z : n.primeFactors, z.val ^ (n.factorization z.val ^ 2) := by
  classical
  let primeAt (z : n.primeFactors) : Fact z.val.Prime := ⟨Nat.prime_of_mem_primeFactors z.property⟩
  let K (z : n.primeFactors) : Sylow z.val (Multiplicative A) := default
  let P (z : n.primeFactors) : Sylow z.val G := default
  have supply (i) (z : n.primeFactors) : ∃ L : Sylow z.val (E i),
      L.toSubgroup.map (S i).rightHom = (P z).toSubgroup := by
    obtain ⟨L, hL⟩ := Sylow.mapSurjective_surjective (S i).rightHom_surjective z.val (P z)
    exact ⟨L, congrArg Sylow.toSubgroup hL⟩
  choose L image_eq using supply
  let sequence i z := localSequence (S i) (K z) (L i z) (P z) (image_eq i z)
  have realize (i) (z) : Nonempty (L i z ≃* U z) := by
    obtain ⟨M, ⟨e⟩⟩ := prescribed i z
    exact ⟨((L i z).equiv M).trans e⟩
  let e i z := (realize i z).some
  let encode (i : ι) (z : n.primeFactors) : GroupExtension (K z) (U z) (P z) :=
    transport (sequence i z) (e i z)
  have inj : Function.Injective encode := by
    intro i j eq
    apply distinct i j
    apply equivalent_of_sylow_sequences (S i) _ (action i) (S j) _ (action j)
    intro p hp hdvd
    have dvd_n : Nat.card G ∣ n := order i ▸
      Subgroup.card_dvd_of_surjective (S i).rightHom (S i).rightHom_surjective
    let z : n.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp.out, hdvd.trans dvd_n, hn⟩⟩
    have common : (sequence j z).Equiv (encode i z) :=
      (congrFun eq z) ▸ transportEquiv (sequence j z) (e j z)
    exact ⟨K z, P z, L i z, L j z, image_eq i z, image_eq j z,
      ⟨(transportEquiv (sequence i z) (e i z)).trans common.symm⟩⟩
  calc
    _ ≤ Nat.card ((z : n.primeFactors) → GroupExtension (K z) (U z) (P z)) :=
      Nat.card_le_card_of_injective _ inj
    _ = _ := Nat.card_pi
    _ ≤ _ := Finset.prod_le_prod' fun z _ =>
      end_map_count_of_orders (K z).card_eq_multiplicity (sizes z) (P z).card_eq_multiplicity

end Erdos1160.AbelianExtensionMultiplicity

end ErdosSylowExtensionCount

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R2.H2 := by
  intro n hn U sizes A finA G action I E order S induced prescribed distinct
  exact ErdosSylowExtensionCount.Erdos1160.AbelianExtensionMultiplicity.fixed_action_product_bound
    (U := fun z => U z) hn sizes (E := fun i => E i) order S induced prescribed distinct
