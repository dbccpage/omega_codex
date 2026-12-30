import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.SharpSchwarz.TestQuotientNorm
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.LeafPairSchwarz

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {T T' : Set Site} {Φ : Pair L L' T T'} {P : CellParameters G} {S : Shape}
  {D : Discs S} {s : Leaf.Stage} {B U Y Y' Y₁ N : Set (Pt (m + 1))} {𝒞 : Set (Set (Pt (m + 1)))} {F : Set Γ} {A : Leaf.Annulus} {Ψ : Pt (m + 1) → ℝ≥0}
  {Z Z₁ Z' : Set G} {z z₀ z₁ : Pt (m + 1)} {μ θ a b c t r E : ℝ} {R : Rows Z' s Φ}

theorem Shape.ball_trans (h : z ∈ S.ball z₀ r) (k : z₁ ∈ S.ball z r) : z₁ ∈ S.ball z₀ r := ⟨apart_le_of h.1 k.1, by simpa using Local.add_le k.2 h.2⟩
theorem Shape.ball_symm (h : z ∈ S.ball z₀ r) : z₀ ∈ S.ball z r := ⟨apart_rev h.1, (norm_sub_rev ..).trans_le h.2⟩

theorem Fits.tube_move {F} {γ} (h : Fits P S B F) (g : γ ∈ F) (i : z₀ ∈ B) (k : γ • z ∈ S.ball z₀ D.inner) (o : t ∈ Icc 0 P.depth) (l : D.inner ≤ r) :
    S.tube z₀ (t + P.loss) r ⊆ γ • S.tube z t r := fun w x => by
  obtain ⟨w, j, rfl⟩ := h.move _ g _ i _ k.1 t o x.1
  exact ⟨w, ⟨j, by simpa using Local.sub_le x.2 (k.2.trans l)⟩, rfl⟩

theorem Faint.near {k f j} (x : Faint k P D z f j b t) (h : Fits P S B {1}) (i : z₀ ∈ B) (n : z ∈ S.ball z₀ D.inner) (l : 10 * P.loss ≤ P.depth) (o : j ∈ Icc 0 5) :
    Faint k P D z₀ f (j + 1) b t := x.mono (fun x e r u => by
  obtain ⟨_, _, _⟩ := And.intro P.loss_pos o
  simpa [add_mul, add_assoc] using h.tube_move (t := x + j * P.loss) (z := z) rfl i (by simpa) (by obtain rfl | rfl := e <;> constructor <;> nlinarith) u) le_rfl le_rfl

variable (𝒞 E A Ψ N t c Y Y₁) in
def Lowers : Prop := ∀ f : Pt (m + 1) → ℝ,
  (∀ V ∈ 𝒞, ∀ U ⊆ V, U ⊆ above A Y₁ → (∀ E > 0, Potential.Rough U (fun z => lg (Ψ z)) E) → Potential.Rough U f E) →
    (∀ z ∈ above A Y₁, f z ≤ lg (Ψ z)) → (∀ z ∈ above A Y₁, z ∈ N → f z ≤ lg (Ψ z) - t) → ∀ z ∈ above A Y, f z ≤ lg (Ψ z) - c

variable (R P D B A Ψ μ θ 𝒞) in
structure Work where
  (Y Y' : Set (Pt (m + 1)))
  (w w' : Φ.κ → Pt (m + 1) → ℝ≥0)
  (C depth : ℝ)
  A' : Leaf.Annulus
  left : Weighted T Y C depth Φ.fst w
  right : Weighted T' Y' C depth Φ.snd w'
  coef (k) : Deep 0 (Φ.coef k)
  level : L'.level ≤ s.2
  measurable : MeasurableSet Z'
  fits : Fits P S B {1}
  wide : S.wide ≤ P.radius
  small : 100 * P.loss ≤ 1 ∧ 0 ≤ θ
  subset : above A B ⊆ Y
  deep : ∀ z ∈ above A B, P.depth + 2 - lg (Ψ z) ≤ depth - C
  out (Z : Set G) : ∀ᶠ p in R.shadow Z, ∀ z ∈ above A B, ∀ e, e = 0 ∨ e = θ ∧ z.base ∉ A.set μ → Val (P.ball z S.wide) ((e - lg (Ψ z) - P.loss) * σ.N p.1) (R.fn p z)
  finite : 𝒞.Finite
  cover : B ⊆ ⋃₀ 𝒞
  tight : ∀ V ∈ 𝒞, ∀ z ∈ V, ∀ w, apart z w ≤ P.radius → w ∈ V
  second (V : 𝒞) : Affinoid (above A' V.1) ∧ above A' V.1 ⊆ Y' ∧ s.Fixes (· ∈ above A' V.1)
  patch (V : 𝒞) : Patch s.2 P D (above A V.1) (above A' V.1)
  fairAbove (V : 𝒞) : R.RowsAnalyticToDepth (above A V.1) (above A' V.1) (depth - C - 1)

namespace Work
variable (h : Work P D B 𝒞 A Ψ μ θ R)

structure Port (z : Pt (m + 1)) where
  V : 𝒞
  mem : z ∈ above A B
  chart : (h.patch V).At z
  taylorTests : TaylorCoefficientTests σ chart.split

def Holds (_ : Work P D B 𝒞 A Ψ μ θ R) (Z : Set G) (Y : Set (Pt (m + 1))) (b a : ℝ) : Prop :=
  ∀ᶠ p in R.shadow Z, ∀ z ∈ Y, Faint s.2 P D z (R.fn p z) 3 (b * σ.N p.1) ((a - lg (Ψ z)) * σ.N p.1)

theorem start (b₀ : 0 ≤ b) (l : b + θ + 1 ≤ P.depth) (sub : Y ⊆ above A B) (e : t = 0 ∨ t = θ ∧ ∀ z ∈ Y, z.base ∉ A.set μ) : h.Holds Z Y b (t - 12 * P.loss) := by
  obtain ⟨_, _, _, _⟩ := And.intro h.finite.to_subtype (And.intro P.loss_pos h.small)
  have : t ≤ θ := by obtain rfl | ⟨rfl, -⟩ := e <;> linarith
  filter_upwards [h.out Z, eventually_all.2 fun V => (R.large (h.patch V)).and ((h.fairAbove V).eventually (h.second V).2.2)] with p out H z i
  obtain ⟨⟨V, c, j⟩, _⟩ := And.intro (h.cover (sub i).1) (h.deep z (sub i))
  obtain ⟨large, ν, _, f, g, an, near⟩ := H ⟨V, c⟩
  have := large.pos
  exact (large.faint (b := b) (t := t - lg (Ψ z) - 12 * P.loss) ⟨j, (sub i).2⟩ (sum_mem fun k _ => Subalgebra.smul_mem _ (mem_ofLevel.2 ⟨_, (an k).2⟩) _)
    (near z ⟨j, (sub i).2⟩).1 (fun w m => out z (sub i) t (e.imp_right (.imp_right (· z i))) w (h.fits.tube_subset (sub i).1 _ le_rfl m))
    (by linarith) (by linarith) (by linarith) (by linarith) fun _ _ _ k => k.trans (p_rpow_le.2 (by grw [← le_max_left]; linarith))).weaken h.fits.thick_pos this.le

variable {h}

theorem Port.subset (o : h.Port z) : (h.patch o.V).piece z ⊆ above h.A' o.V.1 := ((h.patch _).between _ o.chart.mem).subset.trans ((h.patch _).subset _ o.chart.mem _ _ le_rfl)

theorem Port.reads (o : h.Port z₀) : ∀ᶠ p in R.shadow Z, ∀ z ∈ above A (S.ball z₀ D.inner), R.Reads (h.depth - h.C - 1) o.taylorTests p z :=
  ((h.fairAbove o.V).reads o.taylorTests (h.second _).2.2).mono fun _ k z m => k z ⟨h.tight _ o.V.2 _ o.chart.mem.1 z (m.1.1.trans h.wide), m.2⟩

theorem Holds.low (k : h.Holds Z Y b a) (o : h.Port z₀) (n : MeasurableSet Z) (b₀ : 0 ≤ b) (lb : b + θ + 1 ≤ P.depth) (lt : t ≤ θ - lg (Ψ z₀))
    (l : ∀ z ∈ U, z ∈ Y ∧ z ∈ above A (S.ball z₀ D.inner) ∧ t ≤ a - lg (Ψ z)) {π : ∀ i, L'.Idx i → _} (low : ∀ i u, height P D (π i u : o.chart.split.JetIndex₂).2 ≤ b * σ.N i) :
    Low (Φ.slice (o.taylorTests.read Z' π)) Z U (t - 11 * P.loss) := R.low (isTest_comp o.taylorTests.test.1 π) n <| by
  filter_upwards [k, o.reads] with p k H z i u
  obtain ⟨i, j, l⟩ := l z i
  exact (H z j).tap (((k z i).near h.fits o.mem.1 j.1 ((h.patch _).between _ o.chart.mem).loss_le (by norm_num)).weaken h.fits.thick_pos (Nat.cast_nonneg _) (by norm_num) l le_rfl)
    ⟨b₀, by linarith [h.small.2]⟩ (by linarith [h.deep _ o.mem]) _ (low ..)

variable {v : Leaf.Vertex m} {V : Finset Rim} {X : L.Listing v V} {d : Side → ℝ} {e : Bop K} {π : X.J → Bop K} (J : X.Jets d T e π)

variable (Φ P D B Z' Ψ θ) in
def Splits (η : Γ) (j : X.J) : Prop := ∀ z ∈ B, L.toSL η • (X.point j).2 ∈ S.ball z D.inner → ∃ χ : L'.Fun, χ.Analytic univ ∧
  Low χ Z' (S.tube z (5 * P.loss) S.wide) (θ - 3 * P.loss - lg (Ψ (X.point j).2)) ∧
  Low (Φ.swap.slice (J j).read - χ) Z' (S.tube z P.depth D.inner) (P.depth - 5 * P.loss - lg (Ψ (X.point j).2))

variable (f : Scene.IsFine Φ S B F A (·.base) Ψ D.inner X d e)
include f

private theorem mem_ball {η j} (g : η ∈ F) (i : z ∈ L.toSL η • X.piece j) : z ∈ above A (S.ball (L.toSL η • (X.point j).2) D.inner) ∧ Ψ z = Ψ (X.point j).2 := by
  obtain ⟨z, i, rfl⟩ := i
  obtain ⟨a, b⟩ := f.near j z i
  exact ⟨⟨⟨(b η g).2, by simpa [norm_sub_rev] using a⟩, by simpa using (f.subset j i).2⟩, (b η g).1⟩

theorem Holds.core {η j} (k : h.Holds Z Y b a) (o : h.Port z₀) (g : η ∈ F) (n : MeasurableSet Z) (w : Z ⊆ L.window) (b₀ : 0 ≤ b) (lb : b + θ + 1 ≤ P.depth)
    (i : t ∈ Icc 0 1) (la : a + t ≤ θ) (lv : L.toG η • X.leaves j ⊆ Z) (x : L.toSL η • X.piece j ⊆ Y) (sub : Y ⊆ above A B)
    (near : L.toSL η • (X.point j).2 ∈ S.ball z₀ D.inner) (eq : Ψ (X.point j).2 = Ψ z₀) (H : Splits Φ P D B Ψ Z' θ J η j) {π : ∀ i, L'.Idx i → _}
    (low : ∀ i u, height P D (π i u : o.chart.split.JetIndex₂).2 ≤ b * σ.N i) :
    Low (Φ.slice (o.taylorTests.read Z' π)) (L.toG η • X.leaves j) (L.toSL η • X.core d j (X.loss d + t)) (a - lg (Ψ z₀) - 11 * P.loss + t) := by
  obtain ⟨⟨χ, an, x₁, x₂⟩, _, _, ⟨_, _⟩, _, _⟩ := And.intro (H z₀ o.mem.1 near) (And.intro (h.deep _ o.mem) (And.intro P.loss_pos (And.intro i h.small)))
  rw [eq] at x₁ x₂
  have p := o.taylorTests.isBoundedFunctional_read (π := π) h.level h.measurable Φ.right.1
  have s : (Φ.slice (o.taylorTests.read Z' π)).IsSection _ _ := h.left.sum fun k => (p.deep (h.right.low (o.subset.trans (h.second _).2.1) k)).mul (h.coef k)
  obtain ⟨y, y'⟩ := And.intro ((f.subset j).trans h.subset) (x.trans (sub.trans h.subset))
  have c (t) : X.core d j t ⊆ X.piece j := sep_subset ..
  have s' : (Φ.swap.slice (J j).read).IsSection _ _ := h.right.sum fun k => (deep_iff_power.2 ((J j).le (h.left.low ((c _).trans y) k))).mul (h.coef k)
  replace k := k.low (t := a - lg (Ψ z₀)) o n b₀ lb (by linarith) (fun z m =>
    let ⟨a, b⟩ := mem_ball f g m; ⟨x m, a.imp_left (S.ball_trans near), by rw [b, eq]⟩) low
  refine Low.move ((J j).taylor i (by simp only [Pair.slice, map_sum, map_smul, f.left]) ((s.near _ y (X.affinoid j)).mono .rfl fun _ _ => negPower_anti (by linarith))
    (k.move (γ := η⁻¹) s (by linarith) w y' ((c _).trans y) (by simpa [subset_smul_set_iff]) (by rw [map_inv, inv_smul_smul]; exact c _))
    (deep_iff_power.1 (Deep.of_eq ?_ (Φ.slice_swap (fun k => (J j).on_read .rfl (Φ.on_fst k)) (p.on <| Φ.on_snd ·))))) s (by linarith) (X.leaves_subset j) ((c _).trans y)
    ((smul_set_mono (c _)).trans y') .rfl .rfl
  exact o.taylorTests.deep_of_split h.level h.measurable ((h.patch _).between _ o.chart.mem) ⟨b₀, by linarith⟩ low
    ((s'.near _ (h.second _).2.1 (h.second _).1).mono o.subset fun _ _ => negPower_anti (by linarith)) (an.subset (subset_univ _)) (x₁.of_le .rfl .rfl) (x₂.of_le .rfl .rfl)

variable (fin : F.Finite) (ports : ∀ η ∈ F, ∀ j, s.Fixes (· ∈ L.toSL η • X.core d j t) ∧ (L.toSL η • (X.point j).2 ∈ above A B → Nonempty (h.Port (L.toSL η • (X.point j).2))))
include fin ports

theorem Holds.tubes (k : h.Holds Z (above A Y') b a) (n : MeasurableSet Z) (w : Z ⊆ L.window) (ne : Z₁.Nonempty) (wi : Within S.wide Y Y') (sub : Y' ⊆ B)
    (b₀ : θ + 1 ≤ b) (lb : b + θ + 1 ≤ P.depth) (la : a + t ≤ θ) (lt : t ≤ 1) (loss : X.loss d ∈ Icc 0 P.loss) (lδ : P.loss ≤ t)
    (H : ∀ η j, (Z₁ ∩ L.toG η • X.leaves j).Nonempty → (B ∩ L.toSL η • X.piece j).Nonempty → η ∈ F ∧ L.toG η • X.leaves j ⊆ Z ∧ Splits Φ P D B Ψ Z' θ J η j) :
    h.Holds Z₁ (above A Y ∩ X.tubes d t) (b - θ - 1) (a + t - 24 * P.loss) := by
  obtain ⟨_, _, _, ⟨_, _⟩, _, _⟩ := And.intro fin.to_subtype (And.intro X.fintype.finite (And.intro P.loss_pos (And.intro loss h.small)))
  let I := {p : F × X.J // (Z₁ ∩ L.toG p.1 • X.leaves p.2).Nonempty ∧ (Y ∩ L.toSL p.1 • X.piece p.2).Nonempty}
  let c (i : I) := L.toSL i.1.1 • (X.point i.1.2).2
  have self (i : I) : c i ∈ L.toSL i.1.1 • X.piece i.1.2 := smul_mem_smul_set (X.point_mem _).2
  have mem (i : I) : L.toSL i.1.1 • X.piece i.1.2 ⊆ above A Y' := fun w m => let ⟨z, a, b⟩ := i.2.2
    (mem_ball f i.1.1.2 m).1.imp_left fun k => wi.mem a (S.ball_trans (S.ball_symm (mem_ball f i.1.1.2 b).1.1) k).1
  have cov (z) (i : z ∈ above A Y ∩ X.tubes d t) (u) (m : u ∈ Z₁) : ∃ i : I, u ∈ L.toG i.1.1 • X.leaves i.1.2 ∧ z ∈ L.toSL i.1.1 • X.core d i.1.2 t := by
    obtain ⟨η, c, (a : L.toG η • u ∈ _), b⟩ := X.exists_mem_core f.pos (loss.2.trans lδ) u i.2
    rw [← mem_inv_smul_set_iff, ← map_inv] at a b
    have b' := smul_set_mono (sep_subset ..) b
    exact ⟨⟨(⟨η⁻¹, (H _ c ⟨u, m, a⟩ ⟨z, sub (wi.mem i.1.1 (by simpa using D.wide_pos.le)), b'⟩).1⟩, c), ⟨u, m, a⟩, z, i.1.1, b'⟩, a, b⟩
  suffices ∀ i : I, h.Holds Z₁ (above A Y ∩ X.tubes d t ∩ L.toSL i.1.1 • X.piece i.1.2) (b - θ - 1) (a + t - 24 * P.loss) from
    (eventually_all.2 this).mono fun _ k z m => let ⟨i, _, j⟩ := cov z m _ ne.some_mem; k i z ⟨m, smul_set_mono (sep_subset ..) j⟩
  intro i
  obtain ⟨o⟩ := (ports _ i.1.1.2 i.1.2).2 (above_mono sub (mem i (self i)))
  obtain ⟨M, _, π, low, onto⟩ := exists_selection L' P D o.chart.split.ν h.fits.thick_pos (b := b) (by linarith)
  have this (u) (j : {j : I // c j ∈ S.ball (c i) D.inner ∧ Ψ (X.point j.1.2).2 = Ψ (c i)}) :=
    have H := (H _ _ j.1.2.1 ⟨_, sub (mem _ (self j)).1, self j⟩).2
    k.core (t := t - X.loss d) J f o j.1.1.1.2 n w (by linarith) lb ⟨by linarith, by linarith⟩ (by linarith) H.1 (mem j) (above_mono sub) j.2.1 j.2.2 H.2 (low u)
  simp only [add_sub_cancel] at this
  filter_upwards [eventually_all.2 fun u => R.eventually_of_cover (W := Z₁) (isTest_comp o.taylorTests.test.1 (π u)) (fun j => (ports _ j.1.1.1.2 _).1) (this u), o.reads, h.out Z₁]
    with p tap rd out z ⟨m, j⟩
  obtain ⟨⟨near, eq⟩, -, eq'⟩ := And.intro (mem_ball f i.1.1.2 j) (mem_ball f i.1.1.2 (self i))
  replace j := above_mono sub (mem i j)
  obtain ⟨_, _⟩ := And.intro (h.deep z j) (congrArg lg (eq.trans eq'.symm))
  refine (((rd z near).faint (b := b - θ - 1) (b₁ := b) (t := a - lg (Ψ (c i)) - 11 * P.loss + (t - X.loss d)) (fun x l => ?_)
    (fun w m => out z j 0 (.inl rfl) w ⟨apart_le_of ((apart_rev near.1.1).trans h.wide) (h.fits.small _ o.mem.1 _ w m.1),
      by simpa using Local.sub_le m.2 (near.1.2.trans D.inner_lt.le)⟩) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith)).near h.fits j.1
    (S.ball_symm near.1) (by linarith) (by norm_num)).weaken h.fits.thick_pos (Nat.cast_nonneg _)
  obtain ⟨u, x, rfl⟩ := onto _ x l
  refine tap u z (fun k l => ?_) x
  obtain ⟨j, a, b⟩ := cov z m k l
  obtain ⟨x, y⟩ := mem_ball f j.1.1.2 (smul_set_mono (sep_subset ..) b)
  exact ⟨⟨j, S.ball_trans near.1 (S.ball_symm x.1), y.symm.trans (eq.trans eq'.symm)⟩, a, b⟩

omit f fin ports in
theorem Holds.gain (k : h.Holds Z (above A Y₁) b a) (k' : h.Holds Z (above A Y₁ ∩ N) b (a + t)) (G : Lowers Y Y₁ N 𝒞 A Ψ c t E) (sub : Y ⊆ Y₁) (top : Y₁ ⊆ B)
    (b₀ : 0 ≤ b) (lb : b + θ + 1 ≤ P.depth) (la : a + t ≤ θ) (t₀ : 0 ≤ t) (e : 100 * P.loss ≤ E) : h.Holds Z (above A Y) b (a + c - P.loss) := by
  obtain ⟨_, _, _, _⟩ := And.intro h.finite.to_subtype (And.intro P.loss_pos h.small)
  filter_upwards [k, k', h.out Z, eventually_all.2 fun V => (R.large (h.patch V)).and ((h.fairAbove V).eventually (h.second V).2.2)] with p k k' out H z i
  let M (z) := Ici (lg (Ψ z) + -(a + t)) ∩ {c | Faint s.2 P D z (R.fn p z) 3 (b * σ.N p.1) (-c * σ.N p.1)}
  have mem (z) (i : z ∈ above A Y₁) : lg (Ψ z) - a ∈ M z := ⟨mem_Ici.2 (by linarith), by simpa only [mem_ofPred, neg_sub] using k z i⟩
  have le {z c} (m : c ∈ M z) : sInf (M z) ≤ c := csInf_le bddBelow_Ici.inter_of_left m
  have lt {z c} (i : z ∈ above A Y₁) (l : sInf (M z) < c) : Faint s.2 P D z (R.fn p z) 3 (b * σ.N p.1) (-c * σ.N p.1) :=
    let ⟨_, m, _⟩ := exists_lt_of_csInf_lt ⟨_, mem z i⟩ l; Faint.weaken m.2 h.fits.thick_pos (Nat.cast_nonneg _)
  suffices sInf (M z) + a ≤ lg (Ψ z) - c by simpa using lt (c := lg (Ψ z) - (a + c - P.loss)) (above_mono sub i) (by linarith)
  refine G (fun z => sInf (M z) + a) (fun V m U v u floor => ?_) (fun z i => by linarith [le (mem z i)])
    (fun z i j => by linarith [le (z := z) (c := lg (Ψ z) - (a + t)) ⟨mem_Ici.2 (by linarith), by simpa only [mem_ofPred, neg_sub] using k' z ⟨i, j⟩⟩]) z i
  obtain ⟨large, ν, _, f, g, an, near⟩ := H ⟨V, m⟩
  exact (large.rough (R := θ + P.loss) (E := E / 2) (σ := (sInf <| M ·)) (fun z i => ⟨v i, (u i).2⟩) (fun i => ⟨(an i).1, mem_ofLevel.2 ⟨_, (an i).2⟩⟩) (near · · |>.1) b₀
    (by linarith) (by linarith) (by linarith) ((floor (E / 8) (by linarith)).add (.const (-(a + t))) (by linarith)) fun z i =>
      have j := above_mono top (u i)
      ⟨⟨by linarith [h.deep z j], le_csInf ⟨_, mem z (u i)⟩ fun _ => And.left⟩,
        fun w m => (out z j 0 (.inl rfl)).mono (by gcongr; linarith) w (h.fits.tube_subset j.1 _ le_rfl m),
        fun c => ⟨lt (u i), fun a b => le ⟨a, b⟩⟩⟩).add (.const a) (by linarith)

omit f fin ports in
theorem Holds.mono {a' b'} (k : h.Holds Z Y b a) (x : Z₁ ⊆ Z) (y : Y₁ ⊆ Y) (l : b' ≤ b := by linarith) (o : a' ≤ a := by linarith) : h.Holds Z₁ Y₁ b' a' :=
  (k.filter_mono (R.shadow_mono x)).mono fun _ k z m => (k z (y m)).weaken h.fits.thick_pos (Nat.cast_nonneg _)

theorem iterate {Y : ℕ → Set (Pt (m + 1))} {Z : ℕ → Set G} {N : ℕ} (n : ∀ i, MeasurableSet (Z i)) (mono : Monotone Z) (w : Z N ⊆ L.window) (ne : (Z 0).Nonempty)
    (sub : ∀ i ≤ N, Y i ⊆ B) (deep : (N + 1) * (θ + 1) ≤ P.depth) (lt : t ≤ 1) (loss : X.loss d ∈ Icc 0 P.loss) (lδ : 50 * P.loss ≤ c) (lc : c ≤ t) (many : θ ≤ N * (c / 2))
    (gain : ∀ i < N, ∃ Y₁ ⊇ Y i, Within S.wide Y₁ (Y (i + 1)) ∧ ∃ E ≥ 100 * P.loss, Lowers (Y i) Y₁ {z | z ∈ X.tubes d t ∨ z.base ∉ A.set μ} 𝒞 A Ψ c t E)
    (H : ∀ i < N, ∀ η j, (Z i ∩ L.toG η • X.leaves j).Nonempty → (B ∩ L.toSL η • X.piece j).Nonempty → η ∈ F ∧ L.toG η • X.leaves j ⊆ Z (i + 1) ∧
      Splits Φ P D B Ψ Z' θ J η j) : h.Holds (Z 0) (above A (Y 0)) (P.depth - (N + 1) * (θ + 1)) (θ - t) := by
  obtain ⟨_, _, _⟩ := And.intro P.loss_pos h.small
  suffices ∀ j i : ℕ, i + j = N → ∀ a ≤ θ - t, a ≤ j * (c / 2) - t → h.Holds (Z i) (above A (Y i)) (P.depth - (j + 1) * (θ + 1)) a from
    this N 0 (zero_add _) _ le_rfl (by linarith)
  have start {Z Y t} := h.start (Z := Z) (Y := Y) (t := t) (b := P.depth - θ - 1) (by nlinarith [N.cast_nonneg (α := ℝ)]) (by linarith)
  intro j; induction j with
  | zero => intro i e a _ l; push_cast at l ⊢; exact (start (above_mono (sub i e.le)) (.inl rfl)).mono .rfl .rfl
  | succ j I
  intro i e a l₁ l₂
  have o : i < N := by omega
  have b : (j + 1) * (θ + 1) ≤ N * (θ + 1) := by gcongr; exact_mod_cast (by omega : j + 1 ≤ N)
  have z : 0 ≤ j * (θ + 1) := by positivity
  push_cast at l₂ ⊢
  replace I := I (i + 1) (by omega) (a - c / 2) (by linarith) (by linarith)
  obtain ⟨Y₁, big, wi, E, e, G⟩ := gain i o
  have s₁ : Y₁ ⊆ Y (i + 1) := fun _ m => wi.mem m (by simpa using D.wide_pos.le)
  refine (Holds.gain (a := a - c / 2 - 24 * P.loss) (b := P.depth - (j + 1 + 1) * (θ + 1)) (I.mono (mono i.le_succ) (above_mono s₁)) ?_ G big (s₁.trans (sub _ o))
    (by linarith) (by linarith) (by linarith) (by linarith) e).mono .rfl .rfl
  suffices h.Holds _ (above A Y₁ ∩ X.tubes d t) _ _ ∧ h.Holds _ {z ∈ above A B | z.base ∉ A.set μ} _ _ from
    (Eventually.and this.1 this.2).mono fun _ k z m => m.2.elim (k.1 z ⟨m.1, ·⟩) (k.2 z ⟨above_mono (s₁.trans (sub _ o)) m.1, ·⟩)
  exact ⟨(I.tubes J f fin ports (n _) ((mono o).trans w) (ne.mono (mono i.zero_le)) wi (sub _ o) (by linarith) (by linarith) (by linarith) lt loss (by linarith)
    (H i o)).mono .rfl .rfl, (start (sep_subset ..) (.inr ⟨rfl, fun _ => And.right⟩)).mono .rfl .rfl⟩

end Work
end SteinbergForms.Filling.Cells
