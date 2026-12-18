import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace P043

abbrev Rows (n : ℕ) := ZMod n × ZMod n
abbrev SchemeArray (n : ℕ) := Rows n → Fin 4 → ZMod n

/-- Every ordered triple of distinct columns represents each diagonal coset once. -/
def IsD3 {n : ℕ} (A : SchemeArray n) : Prop :=
  0 < n ∧ ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    Function.Bijective (fun a : Rows n => (A a j - A a i, A a k - A a i))

/-- Use the same least nonnegative representative in the larger alphabet. -/
def label {r : ℕ} (q : ℕ) (x : ZMod r) : ZMod q := (x.val : ZMod q)

def Nested (r q : ℕ) : Prop :=
  ∃ (A : SchemeArray q) (B : SchemeArray r) (pick : Rows r ↪ Rows q),
    IsD3 A ∧ IsD3 B ∧ Function.Injective (label (r := r) q) ∧
      ∀ a c, A (pick a) c = label q (B a c)

set_option maxHeartbeats 2000000

private lemma triples (P : Fin 4 → Prop) (i j k : Fin 4)
    (h : i ≠ j) (g : i ≠ k) (l : j ≠ k) (a : P i) (b : P j) (c : P k) :
    (P 0 ∧ P 1 ∧ P 2) ∨ (P 0 ∧ P 1 ∧ P 3) ∨
    (P 0 ∧ P 2 ∧ P 3) ∨ (P 1 ∧ P 2 ∧ P 3) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private def row {n : ℕ} (x y w t : ZMod n) (c : Fin 4) :=
  ![0,x,y,w] c + t

private lemma valid {n : ℕ} [NeZero n] (X Y W T : Rows n → ZMod n)
    (h₀ : ∀ a b, X a = X b → Y a = Y b → a = b)
    (h₁ : ∀ a b, X a = X b → W a = W b → a = b)
    (h₂ : ∀ a b, Y a = Y b → W a = W b → a = b)
    (h₃ : ∀ a b, Y a - X a = Y b - X b → W a - X a = W b - X b → a = b) :
    IsD3 (fun a => row (X a) (Y a) (W a) (T a)) := by
  refine ⟨NeZero.pos n, ?_⟩
  intro i j k h g l
  apply Finite.injective_iff_bijective.mp
  intro a b e
  let D := fun c => row (X a) (Y a) (W a) (T a) c - row (X b) (Y b) (W b) (T b) c
  have ej := congrArg Prod.fst e
  have ek := congrArg Prod.snd e
  dsimp only at ej ek
  have u : D j = D i := by unfold D; grind
  have v : D k = D i := by unfold D; grind
  generalize hd : D i = d at u v
  have m := triples (fun c => D c = d) i j k h g l hd u v
  simp [D, row] at m
  rcases m with m | m | m | m
  · apply h₀ <;> grind
  · apply h₁ <;> grind
  · apply h₂ <;> grind
  · apply h₃ <;> grind

private lemma standard {n : ℕ} [NeZero n] (X Y Z T : Rows n → ZMod n)
    (h : ∀ a b, X a = X b → Y a = Y b → a = b)
    (p : ∀ a b, Y a = Y b ↔ Z a = Z b) :
    IsD3 (fun a => row (X a) (Y a) (X a + Z a) (T a)) := by
  apply valid _ _ _ _ h
  · intro a b e f
    exact h a b e ((p a b).mpr (add_left_cancel (e ▸ f : X b + Z a = X b + Z b)))
  · intro a b e f
    rw [(p a b).mp e] at f
    exact h a b (add_right_cancel f) e
  · intro a b e f
    simp only [add_sub_cancel_left] at f
    have u := (p a b).mpr f
    rw [u] at e
    exact h a b (by grind) u

private lemma labels {r q : ℕ} [NeZero r] (h : r ≤ q) :
    Function.Injective (label (r := r) q) := by
  intro a b e
  have f := congrArg ZMod.val e
  unfold label at f
  rw [ZMod.val_natCast_of_lt (a.val_lt.trans_le h),
      ZMod.val_natCast_of_lt (b.val_lt.trans_le h)] at f
  exact ZMod.val_injective r f

private def L (a : Rows 5) : ZMod 5 :=
  (![![0,1,2,3,4], ![1,0,4,2,3], ![2,3,0,4,1],
     ![3,4,1,0,2], ![4,2,3,1,0]] : Fin 5 → Fin 5 → ZMod 5) a.1 a.2

set_option maxRecDepth 8000 in
lemma nested_two : Nested 2 5 := by
  let f := label (r := 2) 5
  have hf : Function.Injective f := labels (by decide)
  refine ⟨fun a => row a.1 a.2 (L a) 0,
    fun a => row a.1 a.2 (a.1 + a.2) 0,
    ⟨fun a => (f a.1, f a.2), fun _ _ e =>
      Prod.ext (hf (congrArg Prod.fst e)) (hf (congrArg Prod.snd e))⟩,
    ?_, ?_, hf, ?_⟩
  · apply valid Prod.fst Prod.snd L (fun _ => 0) (fun _ _ => Prod.ext)
    all_goals decide +kernel
  · exact standard Prod.fst Prod.snd Prod.snd (fun _ => 0)
      (fun _ _ => Prod.ext) (fun _ _ => Iff.rfl)
  · change ∀ (a : Rows 2) (c : Fin 4), row (label 5 a.1) (label 5 a.2) (L (label 5 a.1, label 5 a.2)) 0 c = label 5 (row a.1 a.2 (a.1 + a.2) 0 c)
    decide +kernel

private lemma interval {n : ℕ} [NeZero n] (a b lo : ℤ)
    (ha : lo ≤ a ∧ a < lo + n) (hb : lo ≤ b ∧ b < lo + n)
    (e : (a : ZMod n) = b) : a = b := by
  have f : ((a - lo : ℤ) : ZMod n) = ↑(b - lo) := by push_cast; rw [e]
  have g := congrArg (fun x : ZMod n => (x.val : ℤ)) f
  change (((a - lo : ℤ) : ZMod n).val : ℤ) = (((b - lo : ℤ) : ZMod n).val : ℤ) at g
  rw [ZMod.val_intCast, ZMod.val_intCast,
    Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at g
  omega

private def partner (h y : ℤ) :=
  if y = h then h - 1 else if y = h - 1 then h else y

private lemma swap_cast {n r : ℕ} [NeZero n] (hr : 3 ≤ r) (hn : r ≤ n)
    (h y : ℤ) (hh : h = ↑(r / 2)) (hy : h - r < y ∧ y ≤ h) :
    Equiv.swap (h : ZMod n) (↑(h - 1 : ℤ)) (y : ZMod n) = ↑(partner h y) := by
  unfold partner
  split
  · subst y; exact Equiv.swap_apply_left _ _
  split
  · subst y; exact Equiv.swap_apply_right _ _
  apply Equiv.swap_apply_of_ne_of_ne
  · intro e
    have := interval y h (h - r + 1) (by omega) (by omega) e
    contradiction
  · intro e
    have := interval y (h - 1) (h - r + 1) (by omega) (by omega) e
    contradiction

private lemma bounded {r : ℕ} (hr : 3 ≤ r) (h y : ℤ)
    (hh : h = ↑(r / 2)) (hy : h - r < y ∧ y ≤ h) :
    |y| + |partner h y| < (r : ℤ) := by
  unfold partner
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> omega

private def start (r : ℕ) (y z : ℤ) := max 0 y - min 0 z - (r - 1 : ℤ)
private def shift (x y z : ℤ) := -min (min 0 y) (min x (x + z))
private def entry (x y z : ℤ) (c : Fin 4) :=
  ![0,x,y,x+z] c + shift x y z

private lemma fits {r : ℕ} (x y z : ℤ) (hz : |y| + |z| < (r : ℤ))
    (hx : start r y z ≤ x ∧ x < start r y z + r) (c : Fin 4) :
    0 ≤ entry x y z c ∧ entry x y z c < (r : ℤ) := by
  unfold start at hx
  simp only [abs_eq_max_neg, max_def, min_def] at hz hx
  fin_cases c <;> simp [entry, shift, min_def] <;> split_ifs at * <;> omega

private lemma lift_entry {r q : ℕ} [NeZero r] (a : ℤ)
    (ha : 0 ≤ a ∧ a < (r : ℤ)) :
    (a : ZMod q) = label q (a : ZMod r) := by
  have e := ZMod.val_intCast (n := r) a
  rw [Int.emod_eq_of_lt ha.1 ha.2] at e
  unfold label
  exact_mod_cast (congrArg (fun b : ℤ => (b : ZMod q)) e.symm)

private lemma row_entry {n : ℕ} (x y z : ℤ) (c : Fin 4) :
    row (x : ZMod n) y (↑x + ↑z) (shift x y z) c = ↑(entry x y z c) := by
  fin_cases c <;> simp [row, entry]

/-- Conjecture 2.9 for all requested orders, with cyclic groups and shared labels. -/
theorem main_theorem : ∀ r : ℕ, 2 ≤ r → Nested r (2 * r + 1) := by
  intro r hr
  by_cases he : r = 2
  · subst r; exact nested_two
  have hr' : 3 ≤ r := by omega
  let q := 2 * r + 1
  have hq : r ≤ q := by unfold q; omega
  let : NeZero r := ⟨by omega⟩
  let : NeZero q := ⟨by omega⟩
  let h : ℤ := ↑(r / 2)
  let Y := fun a : Rows r => h - r + 1 + (a.2.val : ℤ)
  let Z := fun a => partner h (Y a)
  let X := fun a => start r (Y a) (Z a) + (a.1.val : ℤ)
  let T := fun a => shift (X a) (Y a) (Z a)
  have hy (a) : h - r < Y a ∧ Y a ≤ h := by
    have := a.2.val_lt
    unfold Y
    omega
  have hx (a) : start r (Y a) (Z a) ≤ X a ∧ X a < start r (Y a) (Z a) + r := by
    have := a.1.val_lt
    unfold X
    omega
  have inj (n : ℕ) [NeZero n] (hn : r ≤ n) (a b : Rows r)
      (ex : (X a : ZMod n) = ↑(X b)) (ey : (Y a : ZMod n) = ↑(Y b)) : a = b := by
    have ya := hy a
    have yb := hy b
    have u := interval (Y a) (Y b) (h - r + 1) (by omega) (by omega) ey
    have xa := hx a
    have xb := hx b
    have v : Z a = Z b := congrArg (partner h) u
    rw [u,v] at xa
    have w := interval (X a) (X b) (start r (Y b) (Z b)) (by omega) (by omega) ex
    unfold X at w
    rw [u,v] at w
    unfold Y at u
    apply Prod.ext <;> apply ZMod.val_injective r <;> omega
  let F := fun n : ℕ => Equiv.swap (h : ZMod n) (↑(h - 1 : ℤ))
  have hp (n : ℕ) [NeZero n] (hn : r ≤ n) (a) :
      F n (Y a : ZMod n) = ↑(Z a) := swap_cast hr' hn h _ rfl (hy a)
  let pick : Rows r ↪ Rows q := ⟨fun a => (↑(X a), ↑(Y a)),
    fun a b e => inj q hq a b (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  let U := Function.extend pick (fun a => (T a : ZMod q)) (fun _ => 0)
  refine ⟨fun a => row a.1 a.2 (a.1 + F q a.2) (U a),
    fun a => row (X a) (Y a) (↑(X a) + ↑(Z a)) (T a), pick,
    ?_, ?_, labels hq, ?_⟩
  · exact standard Prod.fst Prod.snd (fun a => F q a.2) U
      (fun _ _ => Prod.ext) (fun _ _ => (F q).injective.eq_iff.symm)
  · apply standard (fun a => ↑(X a)) (fun a => ↑(Y a)) (fun a => ↑(Z a))
      (fun a => ↑(T a)) (inj r le_rfl)
    intro a b
    rw [← hp r le_rfl a, ← hp r le_rfl b, (F r).injective.eq_iff]
  · intro a c
    have hu : U (pick a) = ↑(T a) := pick.injective.extend_apply _ _ _
    dsimp only
    rw [hu]
    change row (X a : ZMod q) (Y a) (↑(X a) + F q (Y a)) (T a) c = _
    rw [hp q hq a]
    unfold T
    rw [row_entry, row_entry]
    exact lift_entry _ (fits _ _ _ (bounded hr' h _ rfl (hy a)) (hx a) c)

lemma hypothesis_satisfiable : ∃ r : ℕ, 2 ≤ r := ⟨2, le_rfl⟩

lemma nested_three : Nested 3 7 := main_theorem 3 (by decide)

lemma nested_four : Nested 4 9 := main_theorem 4 (by decide)

end P043
