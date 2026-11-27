import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Category.Grp.Basic

/-! Pyber, “Enumerating finite groups of given order”, Ann. of Math. 137 (1993),
203–220, divides the count into structural choices (Sections 2–4) and a count
of abelian extensions with fixed action (Lemma 5.1). The latter is a separate
finite-group statement with no model-cover assumption. The third input concerns
only the elementary realization of prescribed odd Sylow factors by direct
products. See also Blackburn–Neumann–Venkataraman, Theorem 16.20. -/

open CategoryTheory Erdos1160 Finset
namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R2

/-- The structural choices of abelian kernel, quotient and action for prescribed
Sylow groups, with a uniform quadratic cost in the logarithm of the order. -/
def H1 : Prop := ∃ C : ℕ, ∀ (n m : ℕ), n < 2^m → ∀ U : n.primeFactors → FiniteGrp.{0},
  ∃ (B : ℕ) (A : Fin B → AddCommGrpCat.{0}) (G : Fin B → FiniteGrp.{0})
    (act : ∀ i, DistribMulAction (G i) (A i)),
    B ≤ 2^(C*(m+1)^2) ∧ (∀ i, Finite (A i)) ∧
    ∀ E : FiniteGrp.{0}, Nat.card E = n →
      (∀ z, ∃ L : Sylow z.val E, Nonempty (L ≃* U z)) →
      ∃ (i : Fin B) (S : GroupExtension (Multiplicative (A i)) E (G i)),
        let _ := act i
        ∀ g a, S.conjAct (S.surjInvRightHom g) (.ofAdd a) = .ofAdd (g • a)

/-- Pyber's fixed-action abelian-extension estimate, in terms of the order of
the prescribed Sylow groups in the middle of the labeled exact sequences. -/
def H2 : Prop := ∀ (n : ℕ), n ≠ 0 → ∀ (U : n.primeFactors → FiniteGrp.{0}),
  (∀ z, Nat.card (U z) = z.val ^ n.factorization z.val) →
  ∀ (A : AddCommGrpCat.{0}) [Finite A] (G : FiniteGrp.{0}) [DistribMulAction G A]
    (I : Type 1) (E : I → FiniteGrp.{0}), (∀ i, Nat.card (E i) = n) →
    ∀ S : ∀ i, GroupExtension (Multiplicative A) (E i) G,
      (∀ i g a, (S i).conjAct ((S i).surjInvRightHom g) (.ofAdd a) = .ofAdd (g • a)) →
      (∀ i z, ∃ L : Sylow z.val (E i), Nonempty (L ≃* U z)) →
      (∀ i j, Nonempty ((S i).Equiv (S j)) → i = j) →
      Nat.card I ≤ ∏ z : n.primeFactors, z.val ^ (n.factorization z.val ^ 2)

/-- There are at most g(2^a)g(q) tuples of Sylow isomorphism types. Taking
direct products of their odd factors realizes separate tuples at order q. -/
def H3 : Prop := ∀ (a q : ℕ), Odd q →
  ∃ U : Fin (g (2^a) * g q) → (2^a*q).primeFactors → FiniteGrp.{0},
    ∀ E : FiniteGrp.{0}, Nat.card E = 2^a*q →
      ∃ j, ∀ z, ∃ L : Sylow z.val E, Nonempty (L ≃* U j z)

private theorem count_fibers {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y)
    (b : ℕ) (h : ∀ y, Nat.card {x // f x = y} ≤ b) :
    Nat.card X ≤ Fintype.card Y * b := by
  classical
  calc
    _ = ∑ y, Nat.card {x // f x = y} := by
      rw [← Nat.card_sigma]
      exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _ : Y, b := Finset.sum_le_sum fun y _ => h y
    _ = _ := by simp

private theorem local_product_bound {n m : ℕ} (hn : n ≠ 0) (h : n < 2^m) :
    (∏ z : n.primeFactors, z.val ^ (n.factorization z.val ^ 2)) ≤ 2^((m+1)^2) := by
  have hμ (z : n.primeFactors) : n.factorization z.val ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors z.property).two_le _).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n z.val)).trans h.le)
  calc
    _ ≤ ∏ z : n.primeFactors, (z.val ^ n.factorization z.val)^m := by
      apply Finset.prod_le_prod'
      intro z _
      rw [← pow_mul,pow_two]
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors z.property).pos (Nat.mul_le_mul_left _ (hμ z))
    _ = n^m := by rw [Finset.prod_pow,← Nat.prod_primeFactors_coe_pow_factorization hn]
    _ ≤ (2^m)^m := Nat.pow_le_pow_left h.le _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1.H3 := by
  classical
  rintro ⟨C,models⟩ extension_count profiles
  refine ⟨(C+1)*27,fun a q m odd small => ?_⟩
  let n := 2^a*q
  have hn : n ≠ 0 := (Nat.mul_pos (Nat.two_pow_pos a) odd.pos).ne'
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {E : FiniteGrp.{0} | Nat.card E = n}
  change (Nat.card X)^27 ≤ _
  cases finite_or_infinite X with
  | inr inf => simp [Nat.card_eq_zero_of_infinite]
  | inl fin =>
    let E (x : X) := x.property.choose
    have cardE (x : X) : Nat.card (E x) = n := x.property.choose_spec.1
    have separate (x y : X) (e : E x ≃* E y) : x = y := by
      apply Subtype.ext
      rw [← x.property.choose_spec.2,← y.property.choose_spec.2]
      exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
        (MulEquiv.toGrpIso (X := (E x).toGrp) (Y := (E y).toGrp) e)⟩
    obtain ⟨U,hu⟩ := profiles a q odd
    choose label prescribed using fun x : X => hu (E x) (cardE x)
    have fiber (j : Fin (g (2^a)*g q)) :
        Nat.card {x // label x = j} ≤ 2^((C+1)*(m+1)^2) := by
      let Y := {x // label x = j}
      have hp (y : Y) (z) : ∃ L : Sylow z.val (E y.val), Nonempty (L ≃* U j z) :=
        Eq.mp (congrArg (fun k => ∃ L : Sylow z.val (E y.val), Nonempty (L ≃* U k z)) y.property)
          (prescribed y.val z)
      obtain ⟨B,A,G,act,budget,finA,cover⟩ := models n m small (U j)
      choose i S compat using fun y : Y => cover (E y.val) (cardE _) (hp y)
      let realizes (t : Fin B) (y : Y) : Prop :=
        let _ := act t
        ∃ T : GroupExtension (Multiplicative (A t)) (E y.val) (G t),
          ∀ g a, T.conjAct (T.surjInvRightHom g) (.ofAdd a) = .ofAdd (g • a)
      have original (y : Y) : realizes (i y) y := ⟨S y,compat y⟩
      have per (t : Fin B) : Nat.card {y // i y = t} ≤ 2^((m+1)^2) := by
        let F := {y // i y = t}
        by_cases ne : Nonempty F
        · let _ := finA t
          let _ := act t
          have data (f : F) : realizes t f.val :=
            Eq.mp (congrArg (fun k => realizes k f.val) f.property) (original f.val)
          choose T hT using data
          have sizes (z : n.primeFactors) : Nat.card (U j z) = z.val ^ n.factorization z.val := by
            let _ : Fact z.val.Prime := ⟨Nat.prime_of_mem_primeFactors z.property⟩
            obtain ⟨L,⟨e⟩⟩ := hp ne.some.val z
            rw [← Nat.card_congr e.toEquiv,Sylow.card_eq_multiplicity,cardE]
          apply (extension_count n hn (U j) sizes (A t) (G t) F (fun f=>E f.val.val)
            (fun _ => cardE _) T hT (fun f=>hp f.val) ?_).trans (local_product_bound hn small)
          rintro f f' ⟨e⟩
          exact Subtype.ext (Subtype.ext (separate _ _ e.toMulEquiv))
        · have := not_nonempty_iff.mp ne
          change Nat.card F ≤ _
          simp
      calc
        _ ≤ B * 2^((m+1)^2) := by simpa using count_fibers i _ per
        _ ≤ 2^(C*(m+1)^2) * 2^((m+1)^2) := Nat.mul_le_mul_right _ budget
        _ = _ := by rw [← pow_add]; congr 1; ring
    have total : Nat.card X ≤ (g (2^a)*g q) * 2^((C+1)*(m+1)^2) := by
      simpa using count_fibers label _ fiber
    calc
      _ ≤ ((g (2^a)*g q) * 2^((C+1)*(m+1)^2))^27 := Nat.pow_le_pow_left total 27
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul]; congr 2; ring

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R2
