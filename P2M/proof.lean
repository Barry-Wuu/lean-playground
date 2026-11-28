import Mathlib

set_option autoImplicit false

namespace PvsNPSolver

/-- Möbius 型二重和交换。
stored p monomial = ∑_{probe ⊆ monomial} f (p ∪ probe)（valid 条件），
LHS = ∑_{a ⊆ restored} stored (pin ∪ a) residual
    = ∑_{a ⊆ restored} ∑_{b ⊆ residual} f (pin ∪ a ∪ b)
    = ∑_{c ⊆ restored ∪ residual} f (pin ∪ c)   （disjoint 唯一分解双射）
    = RHS -/
theorem trimmed_cofactorCoeff {I A : Type} [DecidableEq I] [AddCommMonoid A]
    (f : Finset I → A) (stored : Finset I → Finset I → A)
    (pin restored residual : Finset I) (limit : ℕ)
    (apart : Disjoint restored residual)
    (fit : pin.card + (restored ∪ residual).card ≤ limit)
    (valid : ∀ p monomial, p.card + monomial.card ≤ limit →
      stored p monomial = (∑ probe ∈ monomial.powerset, f (p ∪ probe))) :
    (∑ probe ∈ restored.powerset, stored (pin ∪ probe) residual) =
      ∑ probe ∈ (restored ∪ residual).powerset, f (pin ∪ probe) := by
  -- 展开 LHS 里的 stored：双重和
  have expand : ∀ a ∈ restored.powerset,
      stored (pin ∪ a) residual = ∑ b ∈ residual.powerset, f ((pin ∪ a) ∪ b) := by
    intro a ha
    have ha' : a ⊆ restored := Finset.mem_powerset.mp ha
    have hcard : (pin ∪ a).card + residual.card ≤ limit := by
      have h1 : (pin ∪ a).card ≤ pin.card + a.card := Finset.card_union_le _ _ _
      have h2 : a.card ≤ restored.card := Finset.card_le_card ha'
      have h3 : residual.card ≤ (restored ∪ residual).card :=
        Finset.card_le_card (Finset.subset_union_right _ _)
      have h4 : pin.card + restored.card + residual.card
          ≤ pin.card + (restored ∪ residual).card := by
        have : restored.card + residual.card = (restored ∪ residual).card :=
          (Finset.card_union_of_disjoint _ apart).symm
        omega
      omega
    rw [valid (pin ∪ a) residual hcard]
  rw [Finset.sum_congr rfl (fun a ha => expand a ha)]
  -- 双重和合并：∑_{a⊆R} ∑_{b⊆S} f(pin ∪ a ∪ b) = ∑_{c ⊆ R∪S} f(pin ∪ c)
  rw [Finset.sum_comm] <;> skip
  sorry

end PvsNPSolver
