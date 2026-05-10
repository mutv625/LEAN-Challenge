-- Chapter 1
theorem and_intro_test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hq
  exact hp

#check And.intro

axiom construct_and (a b : Prop) (left : a) (right : b) : a ∧ b
#check construct_and


theorem and_intro_untac (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  And.intro hp (And.intro hq hp)

section test
variable (hp : p) (hq : q)
#check And.intro hp hq
#check And
end test


theorem modus_ponens (p q : Prop) (h : p -> q) (hp : p): q := by
  apply h
  apply hp


theorem modus_ponens_untac (p q : Prop) (h : p -> q) (hp : p): q :=
  h hp

theorem obv_modus_ponens (p q : Prop): (p -> q) -> p -> q :=
  fun h hp => h hp

theorem obv_modus_ponens_alt (p q : Prop): p -> (p -> q) -> q :=
  fun (hp : p) (hpq : p -> q) => hpq hp


-- #print Not
-- #print And.comm
-- #print axioms


#check fun (p q : Prop) (h : p -> q) (hp : p) => h hp

#check @(fun (p q : Prop) (h : p -> q) (hp : p) => h hp)

-- Chapter 2
def g (t : Type)(f : Nat -> t) :=
  f 0

#check g
#check @g


-- Chapter 3
open Classical

theorem prac_1 (a b : Prop) (h1 : a ∨ b)(h2 : a → b) : b := by
  cases h1
  case inl ha => exact h2 ha
  case inr hb => exact hb

#check @prac_1

theorem prac_2 (a : Prop) : ¬¬a → a := by
  intro (h : ¬¬a)
  apply Decidable.by_contra
  intro (hna : ¬a)
  apply h hna


-- LEAN game

theorem and_imp_1 (C D S : Prop)(h : C ∧ D → S) : C → D → S := by
  have h1 (c : C) (d : D) : C ∧ D := And.intro c d
  exact fun (a : C) (b : D) => h (h1 a b)

theorem and_imp_2_untac (C D S: Prop)(h : C → D → S) : C ∧ D → S :=
  fun (a : C ∧ D) => h a.left a.right

theorem distribute (C D S : Prop) (h : (S → C) ∧ (S → D)) : S → C ∧ D := by
  have sc : S → C := h.left
  have sd : S → D := h.right
  exact fun (s : S) => And.intro (sc s) (sd s)

theorem unexac (R S : Prop) : R → ((S → R) ∧ (¬S → R)) := by
  have hl (r : R)(s : S) : R := by
    exact r
  have hr (r : R)(s : ¬S) : R := by
    exact r
  exact fun (r : R) => And.intro (hl r) (hr r)

theorem unexac_ans (R S : Prop) : R → ((S → R) ∧ (¬S → R)) :=
  fun r : R ↦ ⟨fun _ : S ↦ r, fun _ : ¬S ↦ r⟩


theorem apply (P Q: Prop)(h'₁: P)(h : P → Q) : Q := by
  apply h
  assumption

theorem ident (P: Prop) : P → P := by
  intro p
  assumption

example (P Q: Prop) : P ∧ Q → Q ∧ P := by
  exact fun a => ⟨ a.right, a.left ⟩

#check And.intro


def times (n m : Nat) : Nat :=
  n * m

set_option pp.all true
#eval times 2 3


-- Challenge

theorem explosion_fun (p q: Prop) (hp : p) (hnp : ¬p): q :=
  False.elim (hnp hp)

theorem explosion_tac (p q: Prop) (hp : p) (hnp : ¬p): q := by
  apply False.elim
  apply hnp
  exact hp

theorem prac_3_fun (p q: Prop) : (p ∨ q) ∧ ¬p → q :=
  fun (h: (p ∨ q) ∧ ¬p) =>
    match h with
    | And.intro (Or.inl (hp : p)) (hnp : ¬p) => False.elim (hnp hp)
    | And.intro (Or.inr hq) _ => hq

theorem prac_3_tac (p q: Prop): (p ∨ q) ∧ ¬p → q := by
  intro h
  cases h
  case intro p_or_q np =>
    cases p_or_q
    case inl hp =>
      exfalso
      exact np hp
    case inr hq =>
      exact hq
