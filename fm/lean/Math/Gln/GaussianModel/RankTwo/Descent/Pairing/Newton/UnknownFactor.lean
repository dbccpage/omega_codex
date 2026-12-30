import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.CutCancellation

namespace RankTwoForms.Descent.Newton
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Samp
variable {K : Lin} [Tensor K] {P : Type}

variable (K P) in
structure Product where
  (F T : Set Site)
  countable : T.Countable
  subset : F ⊆ T
  (W J N : K.Sub Unit)
  A : P → K.Sub Unit
  on_W : On F W
  on_J : On T J
  on_N : On (T \ F) N
  on_A (z) : On (T \ F) (A z)

namespace Product
variable (O : Product K P) (w : Weight P)

instance : HasLim O.A := .of_on (O.countable.mono Set.sdiff_subset) O.on_A

def Bound (G : K.Sub Unit) (B : P → K.Sub Unit) (c Λ : ℝ) : Prop :=
  ∀ D ≤ O.N, On O.Fᶜ D → c ≤ exc (O.W ⊓ G) (O.J ⊔ O.W ⊓ D) + Λ * w fun z => exc D (O.A z ⊔ B z)

def Good (Y V : Samp K P) (c Λ : ℝ) : Prop := ∀ ⦃U B G⦄, U.Countable → Disjoint O.T U → (∀ z, On U (B z)) → sampledSystem₂ ⊤ B = V →
  G ≤ O.N → On (O.F ∪ U)ᶜ G → sampledSystem₂ G O.A = Y → O.Bound w G B c Λ

def Full (x : ℝ) (V : Samp K P) (v c Λ : ℝ) : Prop := ∀ Y, O.Good w Y V (v * (c - Λ * (x * w.mass - w Y.rank))) Λ

variable {O w} {X Y Z V V' V₀ : Samp K P} {G C D : K.Sub Unit} {B : P → K.Sub Unit} {c c' Λ Λ' v v' v₀ t t' x ε η : ℝ} {e : P → ℝ} {n : ℕ}

theorem excess_eq_add_of_le₂ (l : C ≤ G) (c : On O.Fᶜ C) (d : On O.Fᶜ D) :
    exc (O.W ⊓ G) (O.J ⊔ O.W ⊓ D) = exc (O.W ⊓ C) (O.J ⊔ O.W ⊓ D) + exc (O.W ⊓ G) (O.J ⊔ O.W ⊓ (D ⊔ C)) := by
  rw [(On.indep_compl O.on_W d).inf_sup (On.indep_compl O.on_W c), ← sup_assoc, sup_comm _ (O.W ⊓ C)]
  simp only [exc]
  rw [← sup_assoc (O.W ⊓ G) (O.W ⊓ C), sup_of_le_left (inf_le_inf_left _ l)]; ring

theorem good_of_exists (h : ∀ G ≤ O.N, On O.Fᶜ G → sampledSystem₂ G O.A = Y → ∀ S : Set Site, S.Countable →
    ∃ B, HasLim B ∧ (∀ z, On Sᶜ (B z)) ∧ sampledSystem₂ ⊤ B = V ∧ O.Bound w G B c Λ) : O.Good w Y V c Λ := fun U B G u d b v l o y D i f => by
  obtain ⟨S, j, s, g⟩ := On.exists_countable o
  obtain ⟨B', _, b', rfl, bound⟩ := h G l (by sites) y _ (O.countable.union s)
  have := HasLim.of_on u b
  obtain ⟨p, -, e⟩ := sample_eq_iff.1 v
  simp only [top_inf_eq] at e
  obtain ⟨k, fix, move⟩ := Site.exists_glue₂ (T := U ∩ p ⁻¹' (O.T ∪ S)ᶜ) (O.countable.union s) (u.mono Set.inter_subset_left) 1 p
    (Disjoint.mono_right Set.inter_subset_left (by sites)) (disjoint_compl_right.mono (by simp) (Set.image_subset_iff.2 Set.inter_subset_right))
  have F {X : K.Sub Unit} (o : On (O.T ∪ S) X) : perm k X = X := On.fixed o fix
  have := O.subset
  have E (z) : O.A z ⊔ B' z = perm k (O.A z ⊔ B z) := by
    rw [Hom.map_sup, F (by sites [O.on_A z]), ← e, On.congr (On.inter (b z) (on_perm.1 (e z ▸ b' z))) move]
  have r := bound (perm k D) (by rwa [← F (X := O.N) (by sites [O.on_N]), Emb.le_iff])
    (by simpa only [Equiv.image_compl, Site.image_of_fix fun s m => fix s (.inl (this m))] using On.image f k)
  rw [← (perm k).excess_hom_eq]
  simp only [E, Emb.excess_hom_eq] at r
  simpa only [Hom.map_inf, Hom.map_sup, F (On.inr g), F (On.inl O.on_J), F (On.inl (On.mono O.on_W this))] using r

namespace Good

theorem mono (h : O.Good w Y V c Λ) (l : c' ≤ c) (m : Λ ≤ Λ') : O.Good w Y V c' Λ' := fun U B G u d b v i o y D j f => by
  grw [l, h u d b v i o y D j f]; gcongr; exact w.nonneg (by simp)

theorem isSub (h : O.Good w Y V c Λ) (s : Y.IsSub X) : O.Good w X V c Λ := by
  rintro U B G u d b v i o rfl D j f
  obtain ⟨C, l, o, y⟩ := s.exists_avoiding ((O.countable.mono O.subset).union u) o fun z => by sites [O.on_A z]
  grw [h u d b v (l.trans i) o y D j f, l]

theorem bound (h : O.Good w (sampledSystem₂ G O.A) 1 c Λ) (l : G ≤ O.N) (o : On O.Fᶜ G) (i : D ≤ O.N) (d : On O.Fᶜ D) :
    c ≤ exc (O.W ⊓ G) (O.J ⊔ O.W ⊓ D) + Λ * w.share O.A D := by
  simpa [Weight.share] using h (U := ∅) (B := fun _ => ⊥) (by simp) (by simp) (by simp) rfl l (by simpa) rfl D i d

variable (size : V.size = 1) (r : ∀ z, V.rank z = v) (r₀ : ∀ z, V₀.rank z = v₀) (p : 0 ≤ Λ')
include size r r₀ p

theorem step (h : O.Good w Y V₀ c Λ) (h' : O.Good w X (V₀ * V) c' Λ') (s : Step V e X Y) :
    O.Good w X V₀ (c + c' - Λ' * v₀ * w e) (Λ + v * Λ') := by
  rintro U B G u d b rfl i o rfl D j f
  obtain ⟨S, cs, g, dd⟩ := Sys.exists_sites G D
  obtain ⟨M, B', U', u', d', -, b', -, rfl⟩ := V.exists_off ((O.countable.union u).union cs)
  have := HasLim.of_on u b; have := HasLim.of_on u' b'; have := O.subset; have := s.bdd
  obtain rfl : M = ⊤ := rk_eq_card.1 (by simpa using size)
  obtain ⟨C, l, oc, k, y⟩ := s.exists_off (S := O.T ∪ S) (On.inr g) (fun z => by sites [O.on_A z]) (Class.top _) (fun z => by sites [b' z])
    ((O.countable.mono O.subset).union u) o (fun z => by sites [O.on_A z]) (Class.top _) fun z => by sites [b' z]
  rw [inf_top_eq] at l
  have a₁ := h u d b rfl (l.trans i) oc y D j f
  have a₂ := h' (B := fun z => B z ⊔ B' z) (u.union u') (by sites) (fun z => by sites [b z, b' z])
    (by rw [sampled_mul_of_disjoint (S := U) (T := U') (by sites) (Class.top _) b (Class.top _) b', top_inf_eq]) i (by sites) rfl (D ⊔ C)
    (sup_le j (l.trans i)) (by sites)
  have a₃ := w.mono (f := fun z => exc (D ⊔ C) (O.A z ⊔ (B z ⊔ B' z))) (g := fun z => exc D (O.A z ⊔ B z) * v + e z * v₀) fun z => by
    have := O.on_A z; have := b z; have := b' z
    have x := excess_inf_sup_of_on_compl₂ (S := U'ᶜ) (N := D) (A := O.A z ⊔ B z) (N' := ⊤) (A' := B' z) (by sites) (by sites) (by sites) (by sites)
    have y := excess_inf_sup_of_on_compl₂ (S := Uᶜ) (N := C) (A := O.A z ⊔ B' z) (N' := ⊤) (A' := B z) (by sites) (by sites) (by sites) (by sites)
    rw [inf_top_eq, sup_assoc] at x y
    rw [sup_comm (B' z)] at y
    grw [excess_sup_le₂, x, y, ← r z, ← r₀ z, rank_sampledSystem, rank_sampledSystem]; gcongr; exacts [exc_nonneg .., k z]
  simp only [w.map_add, w.mul_const] at a₃
  rw [excess_eq_add_of_le₂ l (by sites) f]
  linear_combination a₁ + a₂ + Λ' * a₃

theorem cuts (h : O.Good w Y V₀ c Λ) (h' : O.Good w Y (V₀ * V) c' Λ') (s : Cuts V n e X Y) (q : 0 ≤ v₀) :
    O.Good w X V₀ (c + n * c' - Λ' * v₀ * w e) (Λ + n * v * Λ') := by
  induction s generalizing c Λ with
  | zero j d k => exact (h.isSub j).mono (by linear_combination Λ' * v₀ * w.nonneg k d) (by simp)
  | @succ _ _ _ _ _ Y Z k s d le ih =>
    have := k.bdd; have := s.bdd
    have j : Z.IsSub Y := by obtain ⟨-, S, N, M, C, A, B, _, _, -, -, -, -, l, -, -, x, y⟩ := s; exact ⟨C, N, A, ‹_›, l.trans inf_le_left, y, x⟩
    have a := w.mono le
    simp only [w.map_add, w.const_mul, size] at a
    refine (ih (h.step size r r₀ p (h'.isSub j) s) (h'.isSub j)).mono ?_ (by push_cast; linarith)
    push_cast; linear_combination Λ' * v₀ * a

theorem bareCut (h : O.Good w Y V₀ c Λ) (h' : O.Good w Y (V₀ * V) c' Λ') (s : X.BareCut w V t η Y) (q : 0 ≤ v₀) (t0 : 0 ≤ t) :
    O.Good w X V₀ (c + t * (c' - Λ' * v₀ * η)) (Λ + t * v * Λ') := fun U B G u d b e i o y D j f => by
  obtain ⟨n, _, s, time, small⟩ := s
  have sub : Y.IsSub X := by
    obtain ⟨Q, q, -, l⟩ := s.exists_isSub
    exact l.trans (by simpa [← one_def, ← q.eq_sampled_source_bot] using (IsSub.refl X).mul (isSub_sampled_of_le (A := fun _ : P => ⊥) (le_top (a := Q.source))))
  have a₀ := h.isSub sub u d b e i o y D j f
  have a₁ := h.cuts size r r₀ p h' s q u d b e i o y D j f
  obtain k | k := le_total (c' - Λ' * v₀ * η) (v * Λ' * w fun z => exc D (O.A z ⊔ B z))
  · linear_combination a₀ + t * k
  · linear_combination a₁ + Λ' * v₀ * small + mul_le_mul_of_nonneg_right time (sub_nonneg.2 k)

end Good

theorem good_of_hasDoubleCut [Complete K] [IsRich K] {c₀ c₁ c₂ c₃ Λ₀ Λ₁ Λ₂ Λ₃ : ℝ} (h : X.HasDoubleCut w V V' t t' x ε)
    (h₀ : O.Full w x 1 1 c₀ Λ₀) (h₁ : O.Full w x V v c₁ Λ₁) (h₂ : O.Full w x V' v' c₂ Λ₂) (h₃ : O.Full w x (V * V') (v * v') c₃ Λ₃)
    (s : V.size = 1) (s' : V'.size = 1) (r : ∀ z, V.rank z = v) (r' : ∀ z, V'.rank z = v')
    (price : Λ₀ + t * v * Λ₁ + t' * v' * (Λ₂ + t * v * Λ₃) = Λ)
    (pos : 0 ≤ t ∧ 0 ≤ t' ∧ 0 ≤ v ∧ 0 ≤ v' ∧ 0 ≤ Λ₀ ∧ 0 ≤ Λ₁ ∧ 0 ≤ Λ₂ ∧ 0 ≤ Λ₃) :
    O.Good w X 1 (c₀ + t * v * c₁ + t' * v' * (c₂ + t * v * c₃) - 3 * Λ * x * (ε * w.mass)) Λ := by
  obtain ⟨t0, t0', v0, v0', p₀, p₁, p₂, p₃⟩ := pos
  have ⟨_, _, _, _⟩ := h.left.generates
  have := w.mass_nonneg
  obtain ⟨Y, Z, c, c', g⟩ := h.bare s s'
  rw [funext r, w.const] at c; rw [funext r', w.const] at c'
  have a := (h₀ Z).bareCut s' r' rank_one p₂ (by rw [one_mul]; exact h₂ Z) c' zero_le_one t0'
  have b := (h₁ Z).bareCut s' r' r p₃ (h₃ Z) c' v0 t0'
  subst price
  refine (a.bareCut (Λ' := Λ₁ + t' * v' * Λ₃) s r rank_one (by positivity) (by rw [one_mul]; exact b) c zero_le_one t0).mono ?_ (by linarith)
  linear_combination (Λ₀ + t * v * Λ₁ + t' * v' * (Λ₂ + t * v * Λ₃)) * g + (2 * Λ₀ + t * v * Λ₁ + t' * v' * Λ₂) * x * ε * this

theorem add_sub_le_rankModulo_of_separating {w' : Weight P} (s : X.IsSub (sampledSystem₂ O.N O.A)) (h : O.Good w X 1 c Λ) (h' : O.Good w' (sampledSystem₂ O.N O.A) 1 c' Λ') :
    c + c' - Λ' * w' X.rank ≤ exc (O.W ⊓ O.N) O.J := by
  have n : On O.Fᶜ O.N := by sites [O.on_N]
  obtain ⟨G, l, o, rfl⟩ := s.exists_avoiding (O.countable.mono O.subset) n fun z => by sites [O.on_A z]
  have a := h.bound l o bot_le (Class.bot _)
  have b := h'.bound le_rfl n l o
  have e := O.excess_eq_add_of_le₂ l o (Class.bot _)
  have z : w.share O.A ⊥ = 0 := by simp [Weight.share, exc]
  simp only [inf_bot_eq, sup_bot_eq, bot_sup_eq, z] at a e
  rw [mean_rank_sampled]; linarith

end RankTwoForms.Descent.Newton.Product
