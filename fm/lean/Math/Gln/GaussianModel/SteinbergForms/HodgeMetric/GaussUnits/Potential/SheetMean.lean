import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Superharmonic
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Haar

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open Filling.Cells (apart)
open Divisor (deg)
open scoped MatrixGroups NNReal Pointwise
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)

theorem uniform_bound [Unbounded (𝒰 : Filter I)] {α : Type} [Nonempty α] {f : I → α → ℝ} (h : ∀ x : I → α, ∃ c, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 c)) :
    ∃ a, ∀ᶠ i in 𝒰, ∀ x, a ≤ f i x := by
  by_contra k
  have := Stokes.Grows.mk (Unbounded.out (l := 𝒰.1))
  obtain ⟨N, t, k⟩ := Stokes.exists_slow fun N : ℕ => Ultrafilter.eventually_not.2 (not_exists.1 k (-N))
  exact Ultrafilter.eventually_not.1 k <| Weight.eventually_forall fun x =>
    (((h x).choose_spec.add_atTop (tendsto_natCast_atTop_atTop.comp t)).eventually_ge_atTop 0).mono fun _ => neg_le_iff_add_nonneg.2

variable (out) in
def along (w : Walk O Γ) (f : I → G × Pt n → ℝ) (i : I) (x : G × Pt n) : ℝ := ∑ g ∈ w.steps (out i), w.prob (out i) g * f i (w.step g x)

theorem walk_near (w : Walk O Γ) (o) {a b : G → ℝ} {ε} (h : ∀ g, |a g - b g| ≤ ε) : |∑ g ∈ w.steps o, w.prob o g * a g - ∑ g ∈ w.steps o, w.prob o g * b g| ≤ ε := by
  simpa only [Walk.law, Weight.ofFinset_apply] using (w.law o).abs_sub_le_const h

variable (X : SpectralGapData Γ) (e : O → ℝ)

def SpectralGapData.walks : Filter (Walk O Γ) := ⨅ (N : O → Set _) (_ : ∀ o, N o ∈ 𝓝 1), 𝓟 {w | (∀ g, w.back g = X.back (g, 1)) ∧ ∀ o, X.Good (N o) (e o) (w.steps o) (w.prob o)}

variable {Y e} {𝒜 : Set (Set (Pt n))} {W : Finset (Wall n)} {f : I → G × Pt n → ℝ} {u : (I → G × Pt n) → ℝ} {κ : ℝ} {x : I → G × Pt n}

theorem SpectralGapData.neBot (p : ∀ o, 0 < e o) : (X.walks e).NeBot := by
  refine (hasBasis_biInf_principal' (fun A a B b => ?_) ⟨⊤, by simp⟩).neBot_iff.2 fun h => ?_
  · exact ⟨A ⊓ B, fun o => inter_mem (a o) (b o), fun _ h => ⟨h.1, fun o => X.mono (h.2 o) inf_le_left⟩, fun _ h => ⟨h.1, fun o => X.mono (h.2 o) inf_le_right⟩⟩
  choose S p a b c using fun o => X.walk (h o) (p o)
  exact ⟨⟨S, p, fun o g _ => a o g, b, (X.back ⟨·, 1⟩), fun _ => X.back_mem _, _, X.compact, fun _ => X.mem _⟩, fun _ => rfl, c⟩

def SpectralGapData.charts (𝒜 : Set (Set (Pt n))) : Set (Set (Pt n)) := {U | ∀ γ ∈ Prod.snd '' X.home, γ • U ∈ 𝒜}

theorem SpectralGapData.eventually_back : ∀ᶠ w in X.walks e, ∀ g, w.back g * (g, 1) ∈ X.home :=
  mem_iInf_of_mem ⊤ (mem_iInf_of_mem (by simp) fun _ h g => h.1 g ▸ X.mem _)

variable (Z : Sized Y)
include Z

theorem Sized.shift_mem (h : x ∈ points 𝒰 Y.disc W) {C} (c : IsCompact C) {v : I → G × SL(n, ℚ_[ℓ])} (m : ∀ᶠ i in 𝒰, v i ∈ C) : Ergodic.shift x v ∈ points 𝒰 Y.disc W := by
  obtain ⟨_, l, a⟩ := h.1.entry
  obtain ⟨R, l, b⟩ := Ergodic.exists_entry_le (c.image continuous_snd) l
  exact ⟨⟨⟨_, c.image continuous_fst, m.mono fun _ h => ⟨_, h, rfl⟩⟩, ⟨R, l, (a.and m).mono fun _ h => b _ ⟨_, h.2, rfl⟩ _ h.1⟩, by simpa [Ergodic.shift] using h.1.base⟩,
    fun l k => (h.2 l k).imp fun _ k => ⟨k.1, k.2.mp ((Z.based.off h.1).mono fun _ o h => h.trans (Wall.abs_sl_smul o ..).ge)⟩⟩

theorem Sized.step_mem (h : x ∈ points 𝒰 Y.disc W) (w : Walk O Γ) (g k : I → G) : (fun i => w.step (g i) (k i, (x i).2)) ∈ points 𝒰 Y.disc W := by
  obtain ⟨_, c, m⟩ := w.compact
  convert Z.shift_mem h c (.of_forall fun i => m (k i * g i)) using 2; simp [Walk.step, Ergodic.shift]

theorem SubOff.along (h : SubOff Y 𝒜 W f) : ∀ᶠ w in X.walks e, SubOff Y (X.charts 𝒜) W (along out w f) := X.eventually_back.mono fun w back R l d p ε o => by
  obtain ⟨R', l, b⟩ := Ergodic.exists_entry_le (X.compact.image continuous_snd) l
  obtain ⟨_, bd, m⟩ := Z.exists_bounded ‹R < 1›
  filter_upwards [h R' l d p ε o] with i h U c a s g
  have mem (k) : (w.back (g * k)).2 ∈ Prod.snd '' X.home := ⟨_, back _, mul_one _⟩
  exact ((NearSub.sum (w.steps (out i)) fun k x => ((h _ (c _ (mem k)) (a.smul _) (forall_mem_image.2 fun z m =>
    ⟨b _ (mem k) z (s z m).1, by simpa [Wall.abs_sl_smul (a.1.log_ne m)] using (s z m).2⟩) ((w.back (g * k)).1 * (g * k))).smul a.1).const_mul (w.nonneg _ k x)).mono
      (by rw [← Finset.sum_mul, w.sum, one_mul])).congr (by simp [Atom.along, Walk.step])

variable [IsTopologicalGroup G] [LocallyCompactSpace (G × SL(n, ℚ_[ℓ]))] (e0 : ∀ o, 0 < e o) (small : Tendsto (e <| out ·) 𝒰 (𝓝 0))
include X e0 small

theorem Super.exists_modulus (h : Super Y 𝒜 W f u κ) : ∃ N : O → Set _, (∀ o, N o ∈ 𝓝 1) ∧ ∀ x ∈ points (G := G) 𝒰 Y.disc W, ∀ C, IsCompact C → ∀ ε > 0, ∀ᶠ i in 𝒰,
    ∀ γ ∈ Γ, ∀ a ∈ C, ∀ b ∈ X.home, (γ * a)⁻¹ * b ∈ N (out i) → |f i (b.1, b.2 • (x i).2) - f i (a.1, a.2 • (x i).2)| ≤ ε := by
  obtain ⟨⟨U, r, p, near⟩, N, cN, nN⟩ := And.intro h.near (exists_compact_mem_nhds (1 : G × SL(n, ℚ_[ℓ])))
  refine ⟨_, fun o => inter_mem nN (prod_mem_nhds (p o).1 (Filling.Ergodic.eventually_dist (X.compact.image continuous_snd) (sub_lt_self 1 (e0 o)) (p o).2)), fun x m C c ε o => ?_⟩
  have H (γ) (k : γ ∈ Γ) : ∀ᶠ i in 𝒰, ∀ a : _ × _, a ∈ C ×ˢ X.home ∧ ((γ * a.1)⁻¹ * a.2).1 ∈ U (out i) ∧
      dist (γ.2 • a.1.2 • (x i).2).entry (a.2.2 • (x i).2).entry < r (out i) → |f i (a.2.1, a.2.2 • (x i).2) - f i (a.1.1, a.1.2 • (x i).2)| ≤ ε := by
    refine Weight.eventually_forall fun a => Ultrafilter.eventually_imp.2 fun l => ?_
    have s := Z.shift_mem m c (l.mono fun _ h => h.1.1); have t := Z.shift_mem m X.compact (l.mono fun _ h => h.1.2)
    exact ((h.tendsto _ t).sub (h.tendsto _ s)).abs.eventually_le_const (by simpa [near _ s _ t γ k (l.mono fun _ => And.right)])
  obtain ⟨R, l, bd⟩ := m.1.entry
  filter_upwards [bd, small.eventually_le_const (sub_pos.2 l), (X.finite ((X.compact.mul cN.inv).mul c.inv)).eventually_all.2 fun γ k => H γ k.1] with i bd l H γ g a x b y k
  exact H γ ⟨g, _, mul_mem_mul y (inv_mem_inv.2 k.1), _, inv_mem_inv.2 x, by group⟩ (a, b) ⟨⟨x, y⟩, k.2.1, by
    simpa [mul_smul] using k.2.2 _ ⟨b, y, rfl⟩ _ (bd.trans (le_sub_comm.1 l))⟩

theorem exists_haar {N} (n : N ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ]))) : ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ {W f u κ}, Super Y 𝒜 W f u κ → ∃ S ∈ X.walks e, ∀ x ∈ points (G := G) 𝒰 Y.disc W,
    ∀ a, (∀ᶠ i in 𝒰, ∀ v ∈ X.home, a ≤ f i (v.1, v.2 • (x i).2)) → ∀ C, IsCompact C → ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ m, ∀ v ∈ C,
      (∀ w ∈ S, ∀ g, |along out w f i (g, v.2 • (x i).2) - m| ≤ 4 * ε) ∧ ∀ t, (∀ k ∈ N, t ≤ f i ((v * k).1, (v * k).2 • (x i).2)) → ρ * (t - ε - a) ≤ m - a := by
  obtain ⟨N, n, sub, cN⟩ := local_compact_nhds n
  refine (X.mean n).imp fun ρ => .imp_right fun mean W f u κ h => ?_
  obtain ⟨⟨M, k, near⟩, T, top⟩ := And.intro (h.exists_modulus X Z e0 small) h.top
  refine ⟨_, mem_iInf_of_mem M (mem_iInf_of_mem k (mem_principal_self _)), fun x m a low C c ε o => ?_⟩
  obtain ⟨T', ab, le⟩ := ((eventually_gt_atTop a).and (eventually_ge_atTop T)).exists
  filter_upwards [low, near x m _ (X.compact.union ((c.mul cN).union (X.compact.mul (c.image (f := fun v => (1, v.2)) (by fun_prop))))) ε o,
    (small.mul_const (T' - a)).eventually_le_const (u := ε) (by simpa)] with i low near err
  obtain ⟨m, A, B⟩ := mean (fun v => f i ((X.back v * v).1, (X.back v * v).2 • (x i).2)) a T' ε _ (k (out i)) ab (fun v => ⟨low _ (X.mem v), (top ..).trans le⟩)
    fun γ g v w l => near (X.back w * γ * (X.back v)⁻¹) (mul_mem (mul_mem (X.back_mem _) g) (inv_mem (X.back_mem _))) _ (.inl (X.mem v)) _ (X.mem w) (by convert l using 1; group)
  have one := mem_of_mem_nhds (k (out i))
  refine ⟨m, fun v c => ⟨fun w s g => (abs_sub_le ..).trans ((add_le_add (walk_near (ε := ε) w (out i) fun k => ?_) (A _ _ _ (s.2 _) (g, v.2))).trans (by linarith)),
    fun t l => B v _ fun k m => ?_⟩⟩
  · have := near (X.back (g * k, v.2) * (X.back (g * k, 1))⁻¹) (mul_mem (X.back_mem _) (inv_mem (X.back_mem _))) _ (.inr (.inr (mul_mem_mul (X.mem (g * k, 1)) ⟨v, c, rfl⟩))) _
      (X.mem (g * k, v.2)) (by convert one using 1; rw [inv_mul_eq_one]; simp [mul_assoc])
    simpa [abs_sub_comm, Walk.step, s.1, mul_smul] using this
  linarith [l k (sub m), neg_le_of_abs_le (near _ (X.back_mem (v * k)) _ (.inr (.inl (mul_mem_mul c m))) _ (X.mem (v * k)) (by rwa [inv_mul_cancel]))]

theorem Super.along_near [Unbounded (𝒰 : Filter I)] (h : Super Y 𝒜 W f u κ) : ∃ r : O → ℝ, (∀ o, 0 < r o) ∧ ∃ S ∈ X.walks e, ∀ w ∈ S, ∀ w' ∈ S,
    ∀ x ∈ points 𝒰 Y.disc W, ∀ y ∈ points 𝒰 Y.disc W, (∀ᶠ i in 𝒰, ∃ γ : SL(n, ℚ_[ℓ]), apart (y i).2 (γ • (x i).2) ≤ r (out i)) →
      ∀ ε > 0, ∀ᶠ i in 𝒰, |along out w f i (y i) - along out w' f i (x i)| ≤ ε := by
  obtain ⟨⟨U, r, p, near⟩, _, -, haar⟩ := And.intro h.near (exists_haar (𝒜 := 𝒜) X Z e0 small univ_mem)
  obtain ⟨S, s, haar⟩ := haar h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  choose δ move d using fun o => ((Leaf.Grids.apart_smul (X.compact.image continuous_snd) (half_pos (p o).2)).and (Ioo_mem_nhdsGT one_half_pos)).exists
  refine ⟨δ, (d · |>.1), _, inter_mem s X.eventually_back, fun w a w' a' x hx y hy k ε o => ?_⟩
  obtain ⟨⟨γ, k⟩, ⟨_, l, b⟩, _, l', b'⟩ := And.intro k.choice (And.intro hx.1.entry hy.1.entry)
  obtain ⟨⟨_, A, mA⟩, _, B, mB⟩ := And.intro (Z.exists_bounded l) (Z.exists_bounded (max_lt one_half_lt_one l'))
  obtain ⟨C, c, bd⟩ := A.exists_isCompact B
  replace c := ((isCompact_singleton (x := (1 : G))).prod c).insert 1
  replace bd : ∀ᶠ i in 𝒰, ((1 : G), γ i) ∈ insert 1 ({1} ×ˢ C) := by
    filter_upwards [k, b, b', mA, mB, hx.1.base] with i k b b' mA mB disc
    exact .inr ⟨rfl, bd _ _ (mA _ b disc) (mB _ (by simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (k.trans (d _).2.le) b')) (by simpa))⟩
  have : Nonempty X.home := ⟨_, X.mem 1⟩
  obtain ⟨_, low⟩ := uniform_bound (f := fun i (v : X.home) => f i (v.1.1, v.1.2 • (x i).2)) fun v => ⟨_, h.tendsto _ (Z.shift_mem hx X.compact (.of_forall fun i => (v i).2))⟩
  have cont : ∀ᶠ i in 𝒰, ∀ g, |f i (w.step g (y i)) - f i (w.step g ((y i).1, γ i • (x i).2))| ≤ ε / 9 := Weight.eventually_forall fun g => by
    have s := Z.step_mem (Z.shift_mem hx c bd) w g (y · |>.1); have t := Z.step_mem hy w g (y · |>.1)
    refine ((h.tendsto _ t).sub (h.tendsto _ s)).abs.eventually_le_const ?_
    rw [near _ s _ t 1 (one_mem _) (k.mono fun i k => ⟨by simpa [Walk.step, -mul_inv_rev] using mem_of_mem_nhds (p _).1, by
      rw [Prod.snd_one, one_smul, dist_eq_norm]; exact (move _ _ ⟨_, a.2 _, mul_one _⟩ _ _ k).trans_lt (half_lt_self (p _).2)⟩)]; simpa
  filter_upwards [cont, bd, haar x hx _ (low.mono fun _ h v m => h ⟨v, m⟩) _ c (ε / 9) (by positivity)] with i cont bd ⟨m, H⟩
  have A := (H _ bd).1 w a.1 (y i).1; have B := (H 1 (.inl rfl)).1 w' a'.1 (x i).1
  rw [Prod.snd_one, one_smul, abs_sub_comm] at B
  exact (abs_sub_le ..).trans ((add_le_add (walk_near w _ cont) ((abs_sub_le ..).trans (add_le_add A B))).trans (by linarith))

end SteinbergForms.Atom
