import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.SiegelCount
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.GenericImage
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.SmallDenominators

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations hiding deg
open GaussianFoundations.Galois Maass RankTwoForms Filter Topology Lin.Sub Filling HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)

variable {K : Lin} [Tensor K] [ValuedField K] {P Γ J ι : Type} [Fintype J] [Fintype ι] {G : DimGroup} [MulAction G P] {V : Variety K G P} {v : V.Var}
  {M : Frame K G P} {ψ : Cell G} {ε : ℝ}

theorem isTwig_leaf {w : ℝ} (m : M ∈ v.frames) (f : V.Fits M ψ) (z : ψ ≠ 0) (l : ∀ i, M.width i ≤ w) :
    IsTwig v.toGround M.sites M.space (M.K · ψ) w (M.unit * ψ.area) := fun W _ o wide ε e => by
  obtain ⟨A, i, -, -, area⟩ := ψ.exists_outside univ_mem (div_pos e M.unit_pos)
  replace area := (le_div_iff₀' M.unit_pos).1 (sub_le_iff_le_add'.2 area)
  refine ⟨.leaf m f z l M.countable le_rfl o, (M.K · A), rfl, rfl, rfl, rfl, fun x => ⟨M.on_K .., M.K_le .., (M.excess_space_le₂ ..).trans (by linarith), ?_⟩, ?_⟩
  · rw [dist_of_le (M.K_anti x i.le), ← excess_of_ge₂ (M.K_anti x i.le)]; exact (M.exc_le x i.le).trans area
  filter_upwards [i.margin_right] with γ h x g c
  have p := V.le_D_sup (A := 0) (f.of_width_le c.mem fun i => (l i).trans (wide i)) f o c x (by simpa using h.about g)
  rwa [W.K_zero, ← Frame.K_smul] at p

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} [Group Γ] [V.Generating] {T : Y.Toric Γ} (φ : Mapped T v)

theorem exists_sections (e : 0 < ε) : ∃ κ > 0, ∀ {B δ : ℝ} {M ψ}, 0 < B → 0 < δ → M ∈ v.frames → V.Fits M ψ → ψ ≠ 0 → (∀ k, M.width k ≤ κ * B) →
    Disjoint Y.sites M.sites → ∃ (g D A : _) (Z : K.Sub (Fin (Y.dim D))), ∃ z ∈ Y.ring, Off M.sites z ∧ 1 - ε ≤ Y.gauss.rank z ∧ deg D = (fun _ => B) ∧
      Sections Y D A (Z.right Unit) ∧ (Y.gauss.mean fun y => exc ((Bop.val (z y)).image (A y)) (M.K (φ.pt (T.move g y)) ψ)) ≤ δ ∧
        exc (Y.frame D ⊓ M.space.pow _) Z ≤ (1 + ε) * (M.unit * ψ.area) * rk (Y.frame D) := by
  obtain ⟨C, C₀, N, N₀, main⟩ := Setup.exists_near φ.chow.chow e
  obtain ⟨κ, κ₀, small⟩ := ((Continuous.tendsto' (f := fun κ : ℝ => N * ((1 + κ + C * κ) ^ (2 * (n - 1)) - (1 + κ) ^ (2 * (n - 1))) +
    (1 + κ) ^ (2 * (n - 1)) * (1 + κ) + κ) (by fun_prop) 0 1 (by simp)).eventually_le_const (lt_add_of_pos_right 1 e)).exists_gt
  refine ⟨κ, κ₀, fun {B δ M ψ} B₀ δ₀ m f ne w off => ?_⟩
  have μ₀ : 0 < M.unit * ψ.area := mul_pos M.unit_pos (Cell.area_pos.2 ne)
  have d : 0 ≤ deg (0 : Filling.Divisor n) := by simp
  obtain ⟨τ, τ₀, tiny⟩ := exists_pos_mul_lt (lt_min δ₀ (mul_pos κ₀ μ₀)) 3
  rw [lt_min_iff] at tiny
  obtain ⟨u, A, 𝓖, ρ, likely, deficit, ⟨mem, mean⟩, close⟩ := main (φ.chow.degrees d) (isTwig_leaf m f ne w) M.countable off (v.const_space m) (by positivity)
    ((1 + κ) * B) (by positivity) τ τ₀
  obtain ⟨g, eq⟩ := φ.onto u⁻¹
  have vol {s : ℝ} (p : 0 ≤ s) : rk (Y.frame (0 + (s * B) • φ.divisor)) = s ^ (2 * (n - 1)) * rk (Y.frame (B • φ.divisor)) := by
    rw [Y.rk_frame, Y.rk_frame, mul_left_comm _ Y.unit, ← Filling.Divisor.volume_smul p, zero_add, smul_smul]
  change rk (Y.frame _) * Y.gauss.mean _ - number Y _ A ≤ N * (rk (Y.frame _) - rk (Y.frame _)) * _ at deficit
  rw [show (1 + κ) * B + C * (κ * B) = (1 + κ + C * κ) * B by ring, vol (by positivity), vol (by positivity)] at deficit
  replace vol := vol (s := 1 + κ) (by positivity)
  have ample := φ.chow.ample d (B := (1 + κ) * B) (by positivity)
  have degree : deg (B • φ.divisor) = fun _ => B := by ext; simp [φ.chow.deg_eq]
  obtain ⟨z, mz, rank, ρ', bdd', pos', mean', kill⟩ := likely _ close (0 + ((1 + κ) * B) • φ.divisor - B • φ.divisor)
    (fun _ => by simp [φ.chow.deg_eq]; nlinarith) τ τ₀
  generalize 0 + ((1 + κ) * B) • φ.divisor = E, B • φ.divisor = D at deficit ample degree vol mz
  obtain ⟨s, oz⟩ := Y.exists_off (Y.countable.union M.countable) mz
  have az : Acts Y (E - D) (s • z) := ⟨Y.perm_mem s mz, oz.left⟩
  have bound {X Z : Y.Pt → K.Sub Unit} {c} (p : 0 ≤ c) (h : ∀ y, exc ((Bop.val ((s • z) y)).image (X y)) (Z y) ≤ c + dist (A y) (M.K (φ.pt (T.move g y)) ψ)) :
      (Y.gauss.mean fun y => exc ((Bop.val ((s • z) y)).image (X y)) (Z y)) ≤ c + 3 * τ := by
    have : Bdd (P := Y.Pt) ρ := .of_mem mem
    refine (Y.gauss.mean.mono_ae (g := fun y => c + (ρ y + τ) + ρ' y) ?_).trans (by simp; linarith [show Y.gauss.mean ρ ≤ τ from mean])
    filter_upwards [kill, φ.pt_move g] with y k e
    by_cases l : dist (A y) (M.K (u • φ.pt y) ψ) ≤ ρ y + τ
    · grw [h, e, eq, inv_inv, l]; linarith [pos' y]
    · exact ((excess_le_rk₂ ..).trans ((rk_mono (Lin.Map.image_mono _ le_top)).trans ((Bop.rank_perm s (z y)).trans_le (k l)))).trans (by linarith [(mem y).1])
  have stable {X : K.Sub Unit} (o : On M.sites X) (y) : (Bop.val ((s • z) y)).image X ≤ X := Lin.Map.image_le_iff.2 fun _ m => by
    simpa using Reduction.ValuationRanks.Valuations.diag_mem (On.indep_compl o (oz.right y)) m
  have r₀ := Y.rk_frame_pos (D := D) (by simpa [Filling.Divisor.Ample, degree])
  obtain ⟨Z, sec, big⟩ : ∃ Z, Sections Y E A Z ∧ number Y E A - κ * (M.unit * ψ.area) * rk (Y.frame D) < rk Z := by
    simpa using number_le.not.1 (sub_lt_self (number Y E A) (by positivity : 0 < κ * (M.unit * ψ.area) * rk (Y.frame D))).not_ge
  have pull := Sections.top.pull sec (D := D) (g := .of fun _ (_ : Unit) => s • z) fun _ _ => az
  obtain ⟨X, eX⟩ := (show ∀ Z, ∃ X : K.Sub (Fin (Y.dim D)), X.right Unit = Z from fun Z =>
    ⟨Z.comap (.pull Prod.snd), by ext; simp [Function.comp_def, Unique.forall_iff]⟩) ((Y.frame D).right Unit ⊓ (acts Y D E (.of fun _ (_ : Unit) => s • z)).preimage Z)
  refine ⟨g, D, _, X, s • z, ⟨_, az.1⟩, oz.right, rank.trans (Y.gauss.rank_perm s).ge, degree, eX ▸ pull, (bound le_rfl fun y => ?_).trans (by linarith), ?_⟩
  · grw [zero_add, ← excess_le_dist₂, ev_unit]; exact excess_mono₃ (Lin.Map.image_le_iff.2 inf_le_right) le_rfl
  obtain ⟨p, o, -, sq, range⟩ := Bop.exists_proj_off Y.countable (On.mono M.on_space off.subset_compl_left)
  have l := ((Sections.top.push (.bot (A := fun _ => ⊥)) (D := D) (E := D) (g := .of fun _ (_ : Unit) _ => p) fun _ _ => ⟨by simpa using Y.const_mem p, fun _ => o⟩).push
    sec (g := .of fun _ (_ : Unit) => s • z) fun _ _ => az).rk_le ample
  have a : (Y.frame D ⊓ M.space.pow _).right Unit ≤ (acts Y D D (.of fun _ (_ : Unit) _ => p)).image ((Y.frame D).right Unit) := fun x m => by
    refine Lin.Map.mem_image.2 ⟨x, mem_right.2 fun _ => (mem_right.1 m _).1, funext fun q => ?_⟩
    obtain ⟨u, -, a⟩ := Lin.Map.mem_image.1 (mem_right.1 m ()).1
    obtain ⟨w, -, b⟩ := Lin.Map.mem_image.1 (range.ge (mem_pow.1 (mem_right.1 m ()).2 q.2))
    have c : Y.act D D 1 (Y.act D D 1 u) = _ := congr($((Frames.Acts.one le_rfl).one_comp) u)
    have e : Bop.val p (Bop.val p w) () = _ := congr(Bop.val $sq w ())
    rw [a] at c; rw [b] at e
    simpa [acts, Y.act_const D o, Reduction.ValuationRanks.Valuations.diag_apply, c] using e
  have b := (bound (X := fun _ => M.space) (Z := A) μ₀.le fun y => by
    grw [stable M.on_space, excess_triangle₄ _ (M.K (φ.pt (T.move g y)) ψ), V.exc_K f, excess_le_dist₂, dist_comm]).trans (add_le_add le_rfl tiny.2.le)
  rw [show exc (Y.frame D ⊓ M.space.pow _) X = exc ((Y.frame D ⊓ M.space.pow _).right Unit) (X.right Unit) by simp, eX, inf_comm _ (Lin.Map.preimage ..),
    excess_inf_right_of_le₃ (by gcongr; exact inf_le_left), FilledFibreForms.excess_preimage₄]
  grw [a]
  simp only [ev_unit, bot_sup_eq, show (Bop.val p).image ⊤ = _ from range, sup_comm (A _), sup_comm Z, vol] at l
  simp only [exc, Weight.map_sub] at b ⊢
  linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (1 + κ) ^ (2 * (n - 1)) * rk (Y.frame D)), mul_le_mul_of_nonneg_left small (mul_pos μ₀ r₀).le]

variable (Y) in
def Solves (w : Weight Y.Pt) (Z : Y.Pt → K.Sub Unit) (c : Y.Pt → Bop K) (f : J → Y.Pt → Bop K) (b : J → ι → Bop K) (l : ℕ) (z e : Y.Pt → Bop K) (δ : ℝ) : Prop :=
  ∃ x : J → ι → Y.Pt → Bop K, (∀ j i, out w Z (z * (c ^ l * ((fun _ => b j i) * e - c * x j i))) ≤ δ) ∧ ∀ i, out w Z (z * (c ^ l * ∑ j, f j * x j i)) ≤ δ

variable (T) in
def shift (s : Equiv.Perm Site) (g : Γ × Matrix.SpecialLinearGroup (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ]) : (Y.Pt → Bop K) →+* Y.Pt → Bop K :=
  RingHom.pi fun y => (MulSemiringAction.toRingHom _ (Bop K) s).comp (Pi.evalRingHom (fun _ => Bop K) (T.move g y))

theorem exists_solves (e : 0 < ε) : ∃ κ > 0, ∀ B > 0, ∀ (J : Type) [Fintype J], ∃ k : ℕ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ {δ : ℝ} {M ψ U} {ι : Type} [Fintype ι] {W : K.Sub ι} {c}
    {f : J → _} {b : J → ι → Bop K}, 0 < δ → M ∈ v.frames → V.Fits M ψ → ψ ≠ 0 → (∀ k, M.width k ≤ κ * B) → U.Countable → Disjoint U M.sites → On (U ∪ M.sites)ᶜ W →
    0 < rk W → c ∈ Y.forms (γ • .std n 1) → (∀ j, f j ∈ Y.forms (γ • .std n 1)) → (∀ y, (c y).On U) → (∀ j y, (f j y).On U) →
    (∀ j x, (fun i => Bop.val (b j i) x ()) ∈ W ⊓ M.space.pow ι) → ∃ l ≤ k, ∃ E : Filling.Divisor n, (∀ k, deg E k ∈ Set.Icc 0 B) ∧ ∃ e ∈ Y.forms E,
      1 - Y.gauss.rank e ≤ (1 + ε) * (rk W * (M.unit * ψ.area)) ∧ ∃ S, On S W ∧ ∃ z ∈ Y.ring, Off (S ∪ U ∪ M.sites) z ∧ 1 - ε ≤ Y.gauss.rank z ∧
        ∀ w : Y.Vertex, w.mean ∈ φ.good → Solves Y w.mean (fun y => M.K (φ.pt y) ψ) c f b l z e δ := by
  obtain ⟨θ, θ₀, small, θ₁, θ₂⟩ := ((ContinuousAt.eventually_lt (f := fun θ : ℝ => (1 + θ) * (1 + θ) + θ) (g := fun θ => (1 + ε) * (1 - θ) ^ (2 * (n - 1))) (x₀ := 0)
    (by fun_prop) (by fun_prop) (by simpa)).and ((eventually_lt_nhds one_pos).and (eventually_lt_nhds e))).exists_gt
  obtain ⟨κ, κ₀, main⟩ := exists_sections φ θ₀
  refine ⟨κ, κ₀, fun B B₀ J _ => ?_⟩
  obtain ⟨k, many, k₀⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (Fintype.card J : ℝ)).eventually_le_const θ₀).and (eventually_gt_atTop 0)).exists
  refine ⟨k, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < θ * B / k)] with γ ⟨γ₀, γ₁⟩ δ M ψ U ι _ W c f b δ₀ m fits ne w u off oW W₀ mc mf oc of mb
  rw [lt_div_iff₀' (by positivity)] at γ₁
  have μ₀ : 0 < M.unit * ψ.area := mul_pos M.unit_pos (Cell.area_pos.2 ne)
  obtain ⟨s₁, d₁⟩ := Site.exists_disjoint M.countable Y.countable
  obtain ⟨g, D, A, Z, z, mz, oz, rz, degree, sec, close, corank⟩ := main B₀ (half_pos δ₀) (v.move_mem m s₁) (fits.move s₁) ne w d₁
  obtain ⟨X, cX, oZ, xz⟩ : ∃ X : Set Site, X.Countable ∧ On X Z ∧ ∀ y, (z y).On X := have ⟨_, c, o⟩ := GaussianFoundations.exists_on Z; have ⟨_, d, p⟩ := Y.exists_on mz.choose_spec
    ⟨_, c.union d, On.inl o, fun y => On.inr (p y)⟩
  obtain ⟨S, cS, sub, sW, sb⟩ := Site.exists_large ((Site.eventually_subset u).and ((eventually_on W).and
    (eventually_all.2 fun j => eventually_all.2 fun i => eventually_on (Bop.val (b j i)).graph)))
  obtain ⟨s, same, away⟩ : ∃ s : Equiv.Perm Site, (∀ x ∈ M.sites, s x = s₁ x) ∧ ∀ x ∈ S, x ∉ M.sites → s x ∉ Y.sites ∪ X := by
    obtain ⟨t, fix, d⟩ := exists_copy M.countable (cS.mono (Set.sdiff_subset (t := M.sites))) ((Y.countable.union cX).preimage s₁.injective) Set.disjoint_sdiff_right
    exact ⟨s₁ * t, fun x m => congrArg s₁ (fix x m), fun x a b => Set.disjoint_right.1 d ⟨x, ⟨a, b⟩, rfl⟩⟩
  have clear (x) (h : x ∈ S ∪ M.sites) : s x ∉ Y.sites := by
    by_cases m : x ∈ M.sites
    exacts [Set.disjoint_right.1 d₁ ⟨x, m, (same x m).symm⟩, fun a => away x (h.resolve_right m) m (.inl a)]
  have eq {X : K.Sub Unit} (o : On M.sites X) : perm s X = perm s₁ X := On.congr o same
  have mem {D a} (s g) (m : a ∈ Y.forms D) : shift T s g a ∈ Y.forms (D.mapDomain (g.2 • ·)) := Y.perm_mem s (T.move_mem g m)
  have on {a : Bop K} {U} {s : Equiv.Perm Site} (o : a.On U) : (s • a).On (s '' U) := by simpa [Bop.On, Class.HasMap, Bop.val_perm] using On.image o s
  have back (a) : shift T s⁻¹ g⁻¹ (shift T s g a) = a := by ext1; simp [shift, ← T.move_mul, T.move_one]
  have less {l : ℕ} (h : l ≤ k) (i) : deg (D - l • (γ • Filling.Divisor.std n 1).mapDomain (g.2 • ·)) i ∈ Set.Icc ((1 - θ) * B) B := by
    have : (l : ℝ) ≤ k := mod_cast h
    simp only [map_sub, map_nsmul, deg_mapDomain, degree]; constructor <;> simp <;> nlinarith [l.cast_nonneg (α := ℝ)]
  have B₁ := mul_pos (sub_pos.2 θ₁) B₀
  have r₀ := Y.rk_frame_pos (D := D) (by simpa [Filling.Divisor.Ample, degree])
  obtain ⟨l, lt, e, me, x, p, q, rank⟩ := exists_count (R := perm s (W ⊓ M.space.pow ι)) (U := s '' U) (b := fun j i => s • b j i)
    (δ := min (δ / 2) (θ * (rk W * (M.unit * ψ.area)) * rk (Y.frame D))) sec
    (On.mono (On.image (Class.inf _ (On.inl (On.inter sW oW)) (Class.pow _ (On.inr M.on_space))) s) (by
      rintro _ ⟨x, m, rfl⟩; have := clear x; have h : x ∈ U → x ∉ M.sites := (Set.disjoint_left.1 off ·); simp at m this ⊢; tauto))
    (Set.disjoint_right.2 (by rintro _ ⟨x, m, rfl⟩; exact clear x (.inl (sub m)))) (mem s g mc) (fun j => mem s g (mf j)) (fun _ => on (oc _)) (fun j _ => on (of j _))
    (fun j i => (on (sb j i)).mono (by rintro _ ⟨x, m, rfl⟩; exact clear x (.inl m))) (fun j x => by
      have l : (col (fun i (_ : Unit) => b j i) ()).range ≤ W ⊓ M.space.pow ι := Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (by convert mb j x; simp)
      replace l := (perm s).mono l
      rw [← col_smul] at l
      convert l (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩); simp) k₀ (fun l h i => B₁.trans_le (less h i).1) (by positivity)
  refine ⟨l, lt.le, _, fun i => by rw [deg_mapDomain]; exact ⟨B₁.le.trans (less lt.le i).1, (less lt.le i).2⟩, _, mem s⁻¹ g⁻¹ me, ?_, S, sW, _, ⟨_, mem s⁻¹ g⁻¹ mz.choose_spec⟩,
    fun y => (on (On.inter (xz _) (oz _))).mono ?_, by grw [← θ₂, rz]; exact ((Y.gauss.rank_perm s⁻¹).trans (T.rank_move mz.choose_spec _)).ge, fun w good => ?_⟩
  · rw [show Y.gauss.rank (shift T s⁻¹ g⁻¹ e) = Y.gauss.rank e from (Y.gauss.rank_perm s⁻¹).trans (T.rank_move me _)]
    have oW' : On (Y.sites ∪ X ∪ s '' M.sites)ᶜ (perm s W) := On.mono (On.image (On.inter sW oW) s) (by rintro _ ⟨x, m, rfl⟩; have := away x; simp at m this ⊢; tauto)
    have a : exc ((perm s (W ⊓ M.space.pow ι)).tens (Y.frame D)) (Z.right ι) ≤ rk W * ((1 + θ) * (M.unit * ψ.area) * rk (Y.frame D)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left corank W₀.le)
      rw [show rk W = rk (perm s W) by simp, Frame.move_space, ← eq M.on_space, ← exc_tens_right_eq_rk_mul (On.indep_compl (Class.inf _ (On.inl (On.inl (Y.on_frame D)))
        (Class.pow _ (On.inr (On.image M.on_space s)))) oW').symm (On.indep_compl (On.inl (On.inr oZ)) oW').symm]
      exact excess_mono₃ (fun x => by simp +contextual [tens]) inf_le_right
    have vol : (1 - θ) ^ (2 * (n - 1)) * rk (Y.frame D) ≤ rk (Y.frame (D - l • (γ • Filling.Divisor.std n 1).mapDomain (g.2 • ·))) := by
      rw [Y.rk_frame, Y.rk_frame, mul_left_comm, ← Filling.Divisor.volume_smul (sub_pos.2 θ₁).le]
      exact mul_le_mul_of_nonneg_left (Filling.Divisor.volume_le fun i => le_of_eq_of_le (by simp [degree]) (less lt.le i).1) Y.unit_pos.le
    refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right vol (sub_nonneg.2 (Y.gauss.rank_le_one e))).trans (rank.trans ?_)) (mul_pos (pow_pos (sub_pos.2 θ₁) _) r₀)
    grw [a, many, min_le_right]
    linarith [mul_le_mul_of_nonneg_right small.le (mul_pos (mul_pos W₀ μ₀) r₀).le]
  · rintro _ ⟨x, ⟨a, b⟩, rfl⟩ h
    have out (m : s⁻¹ x ∈ M.sites) := b ⟨_, m, by rw [← same _ m]; simp⟩
    exact away _ ((h.resolve_right out).elim id (sub ·)) out (.inr (by simpa))
  have key {a} (h : a ∈ Y.ring) (l : out Y.gauss.mean A a ≤ δ / 2) : out w.mean (fun y => M.K (φ.pt y) ψ) (shift T s⁻¹ g⁻¹ (z * a)) ≤ δ := by
    have p := Approx.val (𝓕 := φ.good) (mem s⁻¹ g⁻¹ (mul_mem mz h).choose_spec); have q := φ.chow.near ψ m
    calc _ = out Y.gauss.mean (fun y => M.K (φ.pt y) ψ) (shift T s⁻¹ g⁻¹ (z * a)) := by
          simp only [out, exc, Weight.map_sub, (p.sup q).mean_rk_eq w Y.gauss good φ.chow.le, q.mean_rk_eq w Y.gauss good φ.chow.le]
      _ = _ := (Approx.mean_excess_move T φ.chow.le p q (φ.tendsto g)).symm
      _ ≤ Y.gauss.mean fun y => exc (Bop.val (a y)).range (A y) + exc ((Bop.val (z y)).image (A y)) ((M.move s₁).K (φ.pt (T.move g y)) ψ) := Y.gauss.mean.mono fun y => by
          grw [← (Bop.val (z y)).excess_image_le₄ _ (A y), ← Bop.range_mul, ← excess_triangle₄, ← HodgeMetricFramesVote.excess_perm₃ s, eq (M.on_K ..), ← Bop.span_lattice, ← ValuedField.span_move, ← Bop.lattice_perm, Bop.span_lattice]
          simp [shift, ← T.move_mul, T.move_one]
      _ ≤ δ := by rw [Weight.map_add]; exact (add_le_add l close).trans (by simp)
  have rc : shift T s g c ∈ Y.ring := ⟨_, mem s g mc⟩
  refine ⟨fun j i => shift T s⁻¹ g⁻¹ (x j i), fun j i => ?_, fun i => ?_⟩
  · simpa only [map_mul, map_pow, map_sub, back, show shift T s⁻¹ g⁻¹ (fun _ => s • b j i) = _ from back fun _ => b j i] using
      key (mul_mem (pow_mem rc l) (sub_mem ⟨_, Y.mul_mem (Y.const_mem _) me⟩ (mul_mem rc (x j i).2))) ((p j i).trans inf_le_left)
  · simpa only [map_mul, map_pow, map_sum, back] using
      key (mul_mem (pow_mem rc l) (sum_mem fun j _ => mul_mem ⟨_, mem s g (mf j)⟩ (x j i).2)) ((q i).trans inf_le_left)

end SteinbergForms.Cover.Rational
