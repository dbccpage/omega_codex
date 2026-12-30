import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.WindowLaws
import Gln.Reciprocity.FontaineMazur.Local.Infinity.SharpBoxes
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AlmostHomomorphisms

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem shearDist_le_of_coneAdd_eq (Q : Points) {B : Type} [AddCommGroup B] [Finite B] {θ : Ω → B} {z : Q.Point Ω} {y : Q.Point B}
    {w : Q.Point (B × Ω)} (fixed : Q.shearDist θ z 0 = 0) (eq : w ∔ Q.sum 0 z = Q.sum y z) :
    Q.shearDist θ z y ≤ dist (Q.relabel ((Equiv.prodComm B Ω).trans (shearBy θ)) (Q.sum y 0)) (Q.relabel (.prodComm B Ω) w) := by
  replace eq := congrArg (Q.relabel (.prodComm B Ω)) eq
  simp only [Q.relabel_coneAdd, Q.relabel_prodComm] at eq
  rw [Q.shearDist_eq, dist_eq_zero] at fixed
  rw [Q.shearDist_eq, ← Q.relabel_relabel, Q.relabel_prodComm]
  nth_rw 1 [show Q.sum z y = Q.sum 0 y ∔ Q.sum z 0 by simp [Q.sum_coneAdd_sum]]
  rw [Q.relabel_coneAdd, fixed, ← eq]
  exact dist_coneAdd_right_le ..

theorem Wide.shearDist_zero {B : Type} [AddCommGroup B] [Finite B] {l : ℝ} {f : Ω → ℤ} (h : Wide X l f) (a : ℝ) (θ : Ω → B) :
    G.points.shearDist θ (legs W a l f) 0 = 0 := by
  rw [G.points.shearDist_eq, dist_eq_zero, h.sum_zero W]
  exact relabel_legs W _ fun _ => rfl

theorem Wide.mass_ideal {l : ℝ} {f : Ω → ℤ} (h : Wide X l f) (a : ℝ) : G.points.mass (ideal W a l f) = l - log (Nat.card Ω) := by
  rw [ideal, G.points.mass_coneAdd, h.mass_eq W, G.points.mass_neg, sub_eq_add_neg]

theorem Wide.inner_ideal {l l' : ℝ} {f g : Ω → ℤ} (h : Wide X l f) (h' : Wide X l' g) (a a' : ℝ) :
    ⟪ideal W a l f, ideal W a' l' g⟫ = ⟪legs W a l f, legs W a' l' g⟫ + log (Nat.card Ω) - l - l' := by
  have h₁ : ⟪ideal W a l f, ideal W a' l' g⟫ = _ := G.points.inner_coneAdd_neg ..
  have h₂ : ⟪ideal W a l f, legs W a' l' g⟫ = _ := G.points.coneAdd_neg_inner ..
  linarith [h.mass_ideal W a, h'.mass_eq W a']

variable {I : Type} {S : Scale I} {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, Finite (B i)] {a a' l l' : I → ℝ} {f : ∀ i, A i → ℤ} {g : ∀ i, B i → ℤ} {c : ℕ}

omit [∀ i, Finite (A i)] in
theorem isAlmostHom_of_carries (carries : ∀ i, Carries c (f i)) : S.IsAlmostHom f := by
  choose s card mem using carries
  exact ⟨⟨Scale.fewValues_of_mem_finite (fun i => (s i).finite_toSet)
    ((S.small_const (log c)).mono fun i => Scale.log_natCast_mono (by simpa using card i)) fun i x => mem i x.1 x.2⟩⟩

theorem arrow_of_absorbs (hg : ∀ i, Wide X (l i) (g i)) (hom : S.IsAlmostHom g) {θ : ∀ i, A i → B i} {z : ∀ i, G.points.Point (A i)}
    (close : S.Close (fun i x => g i (θ i x)) f) (fixed : ∀ i, G.points.shearDist (θ i) (z i) 0 = 0)
    (absorbs : ∀ i, (legs W (a i) (l i) fun x : B i × A i => g i x.1 + -f i x.2) ∔ G.points.sum 0 (z i) =
      G.points.sum (legs W (a i) (l i) (g i)) (z i)) :
    S.Arrow (P := fun _ => G.points) θ (fun i => z i ∔ G.points.neg _) fun i => ideal W (a i) (l i) (g i) := by
  have few := ((hom.map_sub (fun i (x : A i × B i) => x.2) fun i x => θ i x.1).trans
    (.sub .rfl (close.comp fun i (x : A i × B i) => x.1))).few
  refine (few.small.short_sqrt.const_mul 4).arrow fun i => (G.points.shearDist_coneAdd_neg ..).trans_le <|
    (shearDist_le_of_coneAdd_eq _ (fixed i) (absorbs i)).trans ?_
  rw [(hg i).sum_zero W, relabel_legs W (g := fun x : A i × B i => g i (x.2 - θ i x.1)) (.trans _ _) (by simp),
    relabel_legs W (f := fun x : B i × A i => g i x.1 + -f i x.2) (g := fun x : A i × B i => -f i x.1 + g i x.2) (.prodComm ..)
      fun _ => add_comm .., logRange,
    Nat.card_eq_card_finite_toFinset (few.finite i)]
  exact Wide.dist_le W (((hg i).add_left fun _ : A i => 0).congr (shearBy (θ i)) (by simp)) ((hg i).add_left fun x => -f i x) _
    fun x => (few.finite i).mem_toFinset.2 ⟨x, by ring⟩

theorem arrow_ideal_of_close (hf : ∀ i, Wide X (l i) (f i)) (hg : ∀ i, Wide X (l' i) (g i)) (hom : S.IsAlmostHom g)
    (lower : ∀ i, a i ≤ a' i) (upper : ∀ i, a' i + l' i ≤ a i + l i) {θ : ∀ i, A i → B i} {r : I → ℤ} (ne : ∀ i, r i ≠ 0)
    (close : S.Close (fun i x => g i (θ i x)) fun i x => r i * f i x) :
    S.Arrow (P := fun _ => G.points) θ (fun i => ideal W (a i) (l i) (f i)) fun i => ideal W (a' i) (l' i) (g i) := by
  refine arrow_of_absorbs W hg hom close (fun i => (hf i).shearDist_zero W ..) fun i => ?_
  have := (hg i).shear W ((hf i).const_mul (neg_ne_zero.2 (ne i))) (lower i) (upper i)
  rw [legs_const_mul W (neg_ne_zero.2 (ne i))] at this
  simpa only [neg_mul] using this

theorem arrow_ideal (hf : ∀ i, Wide X (l i) (f i)) (hg : ∀ i, Wide X (l' i) (g i)) (carries : ∀ i, Carries c (g i))
    (lower : ∀ i, a i ≤ a' i) (upper : ∀ i, a' i + l' i ≤ a i + l i) {θ : ∀ i, A i → B i}
    (eq : ∀ i, ∃ r ≠ 0, ∀ x, g i (θ i x) = r * f i x) :
    S.Arrow (P := fun _ => G.points) θ (fun i => ideal W (a i) (l i) (f i)) fun i => ideal W (a' i) (l' i) (g i) := by
  choose r ne eq using eq
  exact arrow_ideal_of_close W hf hg (isAlmostHom_of_carries carries) lower upper ne (Scale.close_of_eq eq)

theorem isCrudeSubgroup_ideal (hf : ∀ i, Wide X (l i) (f i)) (hom : S.IsAlmostHom f) (a : I → ℝ) :
    S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => ideal W (a i) (l i) (f i) := by
  refine ⟨?_, arrow_ideal_of_close W hf hf hom (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => one_ne_zero) (Scale.close_of_eq (by simp)),
    .of_eq_zero fun i => ?_⟩
  · exact (arrow_of_absorbs W hf hom (θ := fun _ x => x) .rfl (fun _ => G.points.shearDist_whole_zero _)
      fun i => (hf i).drop W (a i) fun x => -f i x).near_left (Scale.short_of_eq fun _ => G.points.whole_coneAdd_neg)
  · have := (G.points.shearDist_coneAdd_neg ..).trans ((hf i).shearDist_zero W (a i) fun x => x)
    rwa [zero_coneAdd] at this

theorem isSharp_ideal (hf : ∀ i, Wide X (l i) (f i)) (carries : ∀ i, Carries c (f i)) (a : I → ℝ) :
    S.IsSharp (P := fun _ => G.points) fun i => ideal W (a i) (l i) (f i) := by
  refine ⟨isCrudeSubgroup_ideal W hf (isAlmostHom_of_carries carries) a, Scale.small_of_nonpos fun i => ?_⟩
  have := (hf i).inner_ideal W (hf i) (a i) (a i)
  rw [EuclideanCone.inner_self, EuclideanCone.inner_self] at this
  linarith [(hf i).mass_ideal W (a i), (hf i).norm_sq W (a i)]

theorem isMeet_ideal (hf : ∀ i, Wide X (l i + l' i) (f i)) (carries : ∀ i, Carries c (f i)) (nonneg : ∀ i, 0 ≤ l i)
    (nonneg' : ∀ i, 0 ≤ l' i) (a : I → ℝ) : IsMeet (P := fun _ => G.points) S (fun i => ideal W (a i) (l i) (f i))
      (fun i => ideal W (a i + l i) (l' i) (f i)) fun i => ideal W (a i) (l i + l' i) (f i) := by
  have h (i) := (hf i).mono (nonneg i) (le_add_of_nonneg_right (nonneg' i))
  have h' (i) := (hf i).mono (nonneg' i) (le_add_of_nonneg_left (nonneg i))
  refine ⟨isSharp_ideal W hf carries a,
    arrow_ideal W hf h carries (fun _ => le_rfl) (fun i => by linarith [nonneg' i]) fun _ => ⟨1, by simp⟩,
    arrow_ideal W hf h' carries (fun i => by linarith [nonneg i]) (fun _ => (add_assoc ..).le) fun _ => ⟨1, by simp⟩, fun i => ?_⟩
  rw [(hf i).mass_ideal W, (h i).mass_ideal W, (h' i).mass_ideal W]
  ring

end FontaineMazurTheory.Local.Infinity.Legs
