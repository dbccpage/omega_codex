import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.LargeTwistRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Filter Topology Transport Finset Robustness.Ranks
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob isoClass_out)
open Language.Thick (coh)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] {κ : Kind 𝒜} {h : G} {L : ℕ} {η η' μ μ' : ℝ} {W : Set G} {β : G → ℝ} {ν : ℝ → ℝ}

structure IsShown (κ : Kind 𝒜) (h : G) (L : ℕ) (β : G → ℝ) (ν : ℝ → ℝ) (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (Q : 𝔸.Mod R) (η μ : ℝ) : Prop where
  near : ∃ M, IsNearIsoOn (Generic.window κ h L) V M η ∧ Generic.IsNear κ h L M Q η ∧ ∀ a, len (M.obj a) ≤ β a * (μ + η)
  under : κ.Under h (ν · * μ) Q

section
variable {M M' V V' : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} {Q Q' : 𝔸.Mod R} {a b : G}

theorem isoError_biprod (f : M.obj a ⟶ V.obj b) (g : M'.obj a ⟶ V'.obj b) {φ : (M ⊞ M').obj a ⟶ (V ⊞ V').obj b}
    (x : (biprod.inl : M ⟶ _).app a ≫ φ = f ≫ (biprod.inl : V ⟶ _).app b) (y : (biprod.inr : M' ⟶ _).app a ≫ φ = g ≫ (biprod.inr : V' ⟶ _).app b) :
    isoError φ ≤ isoError f + isoError g := by
  have all (c) := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.eval 𝒜 (GenericFibreTheory.Rational.Spaces R) c)
  have e : ((GrMod.eval 𝒜 _ a).mapBiprod M M').inv ≫ φ = biprod.map f g ≫ ((GrMod.eval 𝒜 _ b).mapBiprod V V').inv :=
    biprod.hom_ext' _ _ (by simpa [Functor.mapBiprod_inv] using! x) (by simpa [Functor.mapBiprod_inv] using! y)
  have k := ((rank_epi_comp ..).symm.trans ((congrArg rank e).trans (rank_comp_mono ..))).trans (rank_biprod_map ..)
  have l (M M' : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (a) : len ((M ⊞ M').obj a) = len (M.obj a) + len (M'.obj a) := len_short (ShortComplex.Splitting.ofHasBinaryBiproduct M M').shortExact a
  simp only [isoError_eq, l]; erw [k]; linarith

theorem inverts_biprod (x : κ.Inverts M a) (y : κ.Inverts M' a) : κ.Inverts (M ⊞ M') a := fun s m => isoError_eq_zero_iff.1 <| (isoError_nonneg _).antisymm' <|
  (isoError_biprod (M.act _ a s.x) (M'.act _ a s.x) (GrMod.Hom.comm ..).symm (GrMod.Hom.comm ..).symm).trans_eq
    (by rw [isoError_eq_zero_iff.2 (x s m), isoError_eq_zero_iff.2 (y s m), add_zero])

theorem IsNearIsoOn.sum : IsNearIsoOn W M V η → IsNearIsoOn W M' V' η' → IsNearIsoOn W (M ⊞ M') (V ⊞ V') (η + η') := fun ⟨f, x, l⟩ ⟨g, y, k⟩ =>
  ⟨fun c => (biprod.fst : _ ⟶ M).app _ ≫ f c ≫ (biprod.inl : V ⟶ _).app _ + (biprod.snd : _ ⟶ M').app _ ≫ g c ≫ (biprod.inr : V' ⟶ _).app _, fun a b s m => by
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, GrMod.Hom.comm_assoc, reassoc_of% x a b m, reassoc_of% y a b m, GrMod.Hom.comm], fun c => by
    refine (isoError_biprod (f c) (g c) ?_ ?_).trans (add_le_add (l c) (k c)) <;>
      simp only [Preadditive.comp_add, ← Category.assoc, ← GrMod.comp_app, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd] <;> simp⟩

theorem IsShown.sum : IsShown κ h L β ν V Q η μ → IsShown κ h L β ν V' Q' η' μ' → IsShown κ h L β ν (V ⊞ V') (Q ⊞ Q') (η + η') (μ + μ') := by
  rintro ⟨⟨M, s, ⟨has, ⟨Z, u, v, k⟩, reg⟩, le⟩, under⟩ ⟨⟨M', s', ⟨has', ⟨Z', u', v', k'⟩, reg'⟩, le'⟩, under'⟩
  have err {M M' V V' : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} (f : M ⟶ V) (g : M' ⟶ V') (a) :=
    isoError_biprod (f.app a) (g.app a) (GrMod.congr_app (biprod.inl_map f g) a) (GrMod.congr_app (biprod.inr_map f g) a)
  have : (GenericFibreTheory.Rational.Ordinary.spaces 𝔸 R [] 0).Additive := ⟨cohMap_add ..⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (GenericFibreTheory.Rational.Ordinary.spaces 𝔸 R [] 0)
  refine ⟨⟨_, s.sum s', ⟨has.sum has', .iso ((GenericFibreTheory.Rational.Ordinary.spaces 𝔸 R [] 0).mapBiprod Q Q').symm ⟨_, biprod.map u u', biprod.map v v', fun n m => ?_⟩,
    fun n m => (irreg_ext (.biprod Q Q') _).trans (add_le_add (reg n m) (reg' n m))⟩,
    fun a => by grw [show len _ = _ from len_short (ShortComplex.Splitting.ofHasBinaryBiproduct M M').shortExact a, le, le']; linarith only⟩, fun θ m =>
      (under.of_le under' (fun _ s => s.1.le_add (.biprod Q Q')) θ m).trans (mul_add ..).ge⟩
  obtain ⟨⟨i, x, y⟩, i', x', y'⟩ := And.intro (k n m) (k' n m)
  exact ⟨⟨inverts_biprod i.1 i'.1, inverts_biprod i.2.1 i'.2.1, inverts_biprod i.2.2 i'.2.2⟩, (err ..).trans (add_le_add x x'), (err ..).trans (add_le_add y y')⟩

def total' (V : ℕ → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : ℕ → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)
  | 0 => V 0
  | n + 1 => total' V n ⊞ V (n + 1)

theorem exists_sum {t : 𝔸.Mod R → ℝ} (add : κ.IsAdditive h t) {V} {v : ℕ → ℝ} {e} {n : ℕ} (all : ∀ j ≤ n, ∃ Q, IsShown κ h L β ν (V j) Q η μ ∧ |v j - t Q| ≤ e) :
    ∃ Q, IsShown κ h L β ν (total' V n) Q ((n + 1) * η) ((n + 1) * μ) ∧ |∑ j ∈ range (n + 1), v j - t Q| ≤ (n + 1) * e := by
  induction n with
  | zero => simpa using! all
  | succ n ih =>
    obtain ⟨⟨Q, x, l⟩, Q', y, k⟩ := And.intro (ih fun j l => all j (by omega)) (all _ le_rfl)
    simp only [Nat.cast_succ, add_one_mul (n + 1 : ℝ)]
    refine ⟨_, x.sum y, ?_⟩
    grw [add (.biprod Q Q') x.1.choose_spec.2.1.1 (x.sum y).1.choose_spec.2.1.1 y.1.choose_spec.2.1.1, sum_range_succ, add_sub_add_comm, abs_add_le, l, k]

open Frame in
theorem IsNearIsoOn.casts : IsNearIsoOn (Generic.window κ h L) V M η → Generic.Casts ((rowModuleFunctor R 𝒜).obj V) ((rowModuleFunctor R 𝒜).obj M) κ h L η := fun ⟨f, comm, l⟩ =>
  ⟨fun _ => (length_points_obj _).trans_ne ENNReal.ofReal_ne_top, ⟨fun a => (points R).map (f a).hom, fun a b _ m =>
    ((points R).map_comp ..).symm.trans (congr((points R).map ($(comm a b m)).hom).trans ((points R).map_comp ..))⟩, fun n m => le_trans (by
      rw [isoError_eq]; erw [Generic.error, length_points_obj, length_points_obj, erank_points]; simp only [ENNReal.toReal_ofReal, len_nonneg, rank_nonneg]; rfl) (l ⟨_, n, m, .inl rfl⟩)⟩

variable {x y : Axes.Form 𝒜}

def Ends (y : Axes.Form 𝒜) (M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : Prop := ∀ a b, a + y.g = b → M.act a b y.x = 0

theorem Ends.dvd (k : Ends y M) : y ∣ x → Ends x M := by
  rintro ⟨x, rfl⟩ a b -
  rw [mul_comm, mul_x, ← M.act_comp (b := a + y.g) (by simpa using y.mem), k _ _ rfl, zero_comp]

theorem IsQuot.ends : IsQuot y M V → Ends y V ∧ ∀ ⦃x⦄, Ends x M → Ends x V := by
  rintro ⟨p, k⟩
  choose zero _ _ using k
  refine ⟨fun a b e => zero_of_epi_comp (p.app a) ?_, fun x k a b e => zero_of_epi_comp (p.app a) (by rw [← p.comm, k a b e, zero_comp])⟩
  rw [← p.comm, eq_sub_of_add_eq e, zero]

end

variable [NeZero r] {P P' A' k ι : Type} {K : Cox 𝔸 P} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {O : Over 𝒜} {z z' : G}
  {α : Acts F w w' O K z z'} {A : Language.Rich (O.axes 𝔸)} {𝓡 : Set (Axes.Form O.deg)} [Field k] [NumberField k] {Y : GaussianFoundations.Flow} {𝓑 : Period.Boxes k Y ι}
  {𝒯 : AddSubmonoid (Y → ℝ)} (X : Cover R α A 𝓡 𝓑 𝒯) (reg : RegularFrom 𝔸 0) {ψ : Y → ℝ} {m : ℕ}

def usedRows (κ : Kind 𝒜) (h z : G) (N p : ℕ) : Set G := {a | ∃ u ∈ insert 1 κ.unit, ∃ k ≤ 2 * N, ∃ n ≤ N + 1, (k + 1) • h - u.g + (4 * N * n * p) • z = a}

variable (𝔸 W) in
def IsBoxOf (W₀ : Set G) (M : GrMod O.deg (GenericFibreTheory.Rational.Spaces R)) (j y : Axes.Form O.deg) (g : G) (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (η : ℝ) : Prop :=
  ∃ (M₁ M₂ : _) (x : Axes.Form O.deg), IsQuot j M M₁ ∧ IsQuot y M₁ M₂ ∧
    ((GrMod.twistF O.deg _ x.g).obj ((GrMod.twistF O.deg _ g).obj M₂)).restrict (O.map 𝔸).deg O.hom (O.map 𝔸).mem = V ∧ ∀ c ∈ W,
    isoError (M₂.act (c + g) (c + x.g + g) x.x) ≤ 11 * (11 * η) ∧ len (M₂.obj (c + g)) + len (M₁.obj (c + g - y.g)) ≤ len (M₁.obj (c + g)) + 11 * η ∧
      ∀ a ∈ [c + g, c + g - y.g], a ∈ W₀ ∧ a - j.g ∈ W₀ ∧ len (M₁.obj a) + len (M.obj (a - j.g)) ≤ len (M.obj a) + η

structure Cover.Suits (ψ : Y → ℝ) (m N : ℕ) (κ : Kind 𝒜) (h : G) (U : Set O.B') (J : ι) : Prop where
  mem : ψ ∈ 𝒯
  pos : 0 < m
  ample : IsAmple A h
  moves : Nonempty (Rate.Moves O.deg .univ)
  band : Dom A h (power r • m • X.band ψ)
  slow : Dom A ((N : ℝ)⁻¹ • h) ((2 * m * ((∫ σ, ψ σ) + 1)) • z')
  ties : ∀ ρ ∈ 𝓡, Dom A ((N : ℝ)⁻¹ • h) (2 • 2 • ρ.g)
  kill : ∀ x ∈ κ.kill, ∀ N : IsomorphismClass (O.axes 𝔸) R, ((O.cox K).sheaves A.regular R).LiesOn (X.spot (𝓑.prime J)).wide N →
    Annihilates₂ (((O.cox K).form (X.band ψ) ^ m) ^ power r) N → Annihilates₂ (O.form x) N
  unit : ∀ x ∈ κ.unit, ∃ a ≥ 0, K.form (plane z z' a) = x
  nef : ∀ x ∈ κ.unit, x.g ∈ A.nef ∧ h - x.g ∈ A.nef
  sections : (∀ s ∈ κ.U, O.hom s ∈ U) ∧ ∀ e, (α.form e).x ∈ U

local notation "𝕋" => K.sheaves reg R

variable (r) in
irreducible_def rowCount (L : ℕ) : ℕ := ((eventually_larger r L).and (eventually_gt_atTop (L + (Robustness.Hodge.scale r).b₁.toNat))).exists.choose

theorem le_rowCount : L ≤ rowCount r L := by
  rw [rowCount_def]; exact le_self_add.trans ((eventually_larger r L).and (eventually_gt_atTop (L + (Robustness.Hodge.scale r).b₁.toNat))).exists.choose_spec.2.le

variable (r) in
def boxSumErrorCostConstant (L : ℕ) : ℝ := (rowCount r L + 2 * (1 + 4 * cost r L * splitCostConstant r)) * 11 ^ 2

variable (r) in
def boxSumConstantCost : ℝ := (1 + 3 * splitCostConstant r) * (1 + cost r 1) ^ 2

set_option maxHeartbeats 800000 in
theorem Cover.Suits.exists_shown {U J} (s : X.Suits ψ m (rowCount r L) κ h U J) (dom : ∀ a, Dom A (β a • h) a) {ξ : ℝ} (pos : 0 < ξ) (lim : Tendsto ν (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ E, X.IsUnder ψ ε E → ∀ᶠ p : ℕ in atTop, ∀ ⦃Q₀ W₀ M μ η V a⦄ (k : IsLight A 𝓡 U (h + (4 * p) • z) μ Q₀ ν), Rounds W₀ M Q₀ η → ξ * μ ≤ η → 0 ≤ a →
      (∀ ρ ∈ 𝓡, Ends ρ M) → IsBoxOf 𝔸 (usedRows κ h z (rowCount r L) p) W₀ M (α.form (X.fibre J) ^ p) (α.form E ^ m) (plane z z' a) V η →
      ∃ Q : 𝔸.Mod R, IsShown κ h L (fun a => cost r (β a) * rowCount r L) ν V Q (boxSumErrorCostConstant r L * η) (boxSumConstantCost r * μ) ∧
        (𝕋).LiesOn (X.toFibre k.tied J).special (ob Q) ∧ ∀ ⦃a δ φ v⦄, (𝕋).IsTest ((𝕋).LiesOn (X.toFibre k.tied J).special) a δ → X.IsOver φ ε E →
          (X.system k.tied).Has reg J φ δ v → |m * p * v - δ (ob Q)| ≤ a * (ξ * μ) := by
  have larger := ((eventually_larger r L).and (eventually_gt_atTop (L + (Robustness.Hodge.scale r).b₁.toNat))).exists.choose_spec
  rw [← rowCount_def] at larger
  unfold boxSumErrorCostConstant boxSumConstantCost
  generalize rowCount r L = T at s larger
  obtain ⟨larger, long⟩ := larger
  have nz : z ∈ A.nef := X.nef ▸ (X.spot (𝓑.prime J)).nef; have nef := s.ample.nef; have T0 : 0 < T := by omega
  have up {g} (d : Dom A ((T : ℝ)⁻¹ • h) g) : Dom A h g := one_smul ℝ h ▸ d.of_le nef (Nat.cast_inv_le_one T)
  obtain ⟨C, -, box⟩ := X.exists_box reg s.mem J s.pos s.ample s.band (up s.slow) (up <| s.ties · ·)
  have tiny := (continuous_const_mul (128 * (d + 1) : ℝ)).tendsto' 0 0 (mul_zero _) |>.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  have small (c : ℝ) : ∀ᶠ ε in 𝓝[>] 0, c * ν (128 * (d + 1) * ε) ≤ ξ := ((lim.comp (tendsto_nhdsWithin_iff.2
    ⟨tiny, eventually_nhdsWithin_of_forall fun _ => mul_pos (by positivity : (0 : ℝ) < 128 * (d + 1))⟩)).const_mul c).eventually_le_const (by simpa)
  filter_upwards [self_mem_nhdsWithin, tiny.eventually_le_const one_pos, small C, small (bandTailCostConstant r d)] with ε ε0 l₁ l₂ l₃ E under
  filter_upwards [box ε ε0 l₁ E under, tendsto_natCast_atTop_atTop.eventually_ge_atTop (m * (degrees E).1)]
  rintro p ⟨dj, dy, box⟩ large Q₀ W₀ M μ η _ a k rounds le a0 ends ⟨M₁, M₂, x, q₁, q₂, rfl, rows⟩
  obtain ⟨on, N, split, value⟩ := box k s.sections.2
  have big := add_mem nef (nsmul_mem nz (4 * p)); have light := (k.cut big dj).cut big dy; have apart := X.apart (𝓑.prime J); have lies := on _ fun _ _ => Tests.Mods.nil_of_kills
  have μ0 := (size_nonneg ..).trans k.size; have η0 := (mul_nonneg pos.le μ0).trans le; have := splitCostConstant_nonneg (r := r); have := cost_twist_constant_pos r L; have := cost_twist_constant_pos r 1
  replace rounds := (rounds.cut (W' := {x | ∃ c ∈ usedRows κ h z T p, x ∈ [c + plane z z' a, c + plane z z' a - (α.form E ^ m).g]}) q₁ fun a ⟨c, m, o⟩ => (rows c m).2.2 a o).cut
    (W' := (· + plane z z' a) '' usedRows κ h z T p) q₂ (Set.forall_mem_image.2 fun c m => ⟨⟨c, m, .head _⟩, ⟨c, m, .tail _ (.head _)⟩, (rows c m).2.1⟩)
  have one : (1 : Axes.Form 𝒜).g = 0 := rfl
  obtain ⟨near, thick⟩ := split.isNear (L := L) light lim (X.spot _) apart ⟨nef, nz⟩ on (fun n l => ((X.spot _).row_eq lies a rfl).2.trans_le
    (rounds.2 _ ⟨(n + 1) • h, ⟨1, .inl rfl, n, by omega, 0, by simp [one]⟩, rfl⟩)) (by grw [← mul_assoc, l₃]; linarith only [le, η0]) s.kill s.unit s.sections.1
  have sub : {a | ∃ c ∈ insert (h + (4 * T * p) • z) (Generic.window κ h L), ∃ n ≤ T, c + n • (h + (4 * T * p) • z) = a} ⊆ usedRows κ h z T p := by
    rintro _ ⟨_, rfl | ⟨i, m, rfl | ⟨u, o, rfl⟩⟩, n, l, rfl⟩ <;> try (obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 (mem_Icc.1 m).1; rw [mem_Icc] at m)
    exacts [⟨1, .inl rfl, n, by omega, n + 1, by omega, by rw [one]; module⟩, ⟨1, .inl rfl, i + n, by omega, n, by omega, by rw [one]; module⟩,
      ⟨u, .inr o, i + n, by omega, n, by omega, by module⟩]
  obtain ⟨f, err⟩ : ∃ f : (GrMod.twistF O.deg _ (plane z z' a)).obj M₂ ⟶ (GrMod.twistF O.deg _ x.g).obj ((GrMod.twistF O.deg _ (plane z z' a)).obj M₂),
    ∀ c ∈ usedRows κ h z T p, isoError (f.app c) ≤ 11 * (11 * η) := ⟨NatTrans.app (F := 𝟭 _) (G := GrMod.twistF O.deg _ x.g) (toTwistF (x := x.cen) ..) _, by exact fun c m => (rows c m).1⟩
  replace larger := @larger ⟨⟨A, ⟨R⟩⟩, s.moves.some, h + (4 * T * p) • z, s.ample.add (nsmul_mem nz (4 * T * p)), ⟨∅, ∅, ∅⟩⟩ (Generic.window κ h L) _ _
    (cut (α.form E ^ m) (cut (α.form (X.fibre J) ^ p) Q₀)) (11 * (11 * η)) f
  obtain ⟨Z, first, second, size, dies⟩ := larger (by
      rintro _ ⟨n, m, rfl | ⟨u, o, rfl⟩⟩ <;> have top := add_mem (nef_sub nef (mem_Icc.1 m).2) (nsmul_mem nz (L * (4 * T * p)))
      exacts [⟨nsmul_mem nef n, Set.mem_of_eq_of_mem (by dsimp only; module) top⟩, ⟨Set.mem_of_eq_of_mem (by dsimp only; module)
        (add_mem (nef_sub nef (mem_Icc.1 m).1) (s.nef u o).2), Set.mem_of_eq_of_mem (by dsimp only; module) (add_mem top (s.nef u o).1)⟩])
    ⟨rounds.1.twist (y := O.form (K.form (plane z z' a))) (fun c => (X.spot _).isIso lies apart.1 (apart.2 a a0) rfl) fun c m => Set.mem_image_of_mem (· + plane z z' a) (sub m),
      fun c m => ((X.spot _).row_eq lies a rfl).2.trans_le (rounds.2 _ ⟨c, sub m, rfl⟩)⟩ fun c m => err c (sub m)
  have fades {y : Axes.Form O.deg} (n : ℕ) (n0 : n ≠ 0) (e : Ends y M₂) (d : Dom A ((T : ℝ)⁻¹ • h + (4 * p : ℝ) • z) (n • y.g))
      (k : Annihilates₂ (y ^ n) (((ob Q₀).cone (α.form (X.fibre J) ^ p)).cone (α.form E ^ m))) : NilpotentlyAnnihilates y (ob Z) :=
    ⟨n, dies _ (d.congr (by dsimp only; match_scalars <;> field_simp) (pow_g ..).symm) (by rwa [obj_cut_eq_cone, obj_cut_eq_cone]) fun c => e.dvd (dvd_pow_self y n0) _ _ (by dsimp only; abel)⟩
  have q : 0 < 2 * m * ((∫ σ, ψ σ) + 1) := by have := s.pos; have : 0 ≤ ∫ σ, ψ σ := MeasureTheory.integral_nonneg (X.supply.profile s.mem).1; positivity
  have d₁ : 0 ≤ (degrees E).1 := (degrees_nonneg E).1; have d₂ : 0 ≤ (degrees E).2 := (degrees_nonneg E).2
  have wide := X.meets k.tied J under.1 (N := ob Z) (fun ρ o => have o := X.relations_le k.tied J o; fades (2 * 2) (by simp) (q₂.ends.2 (q₁.ends.2 (ends ρ o)))
      (((s.ties ρ o).add (dom_smul (.refl nz) (abs_zero.trans_le (by positivity : (0 : ℝ) ≤ 4 * p)))).congr) (by rw [pow_mul]; exact ((k.tied ρ o).cone _).cone _))
    (.of_pow (fades (2 * 2) (by simp) (q₂.ends.2 q₁.ends.1) (((dom_smul (.refl nef) (abs_zero.trans_le (inv_nonneg.2 T.cast_nonneg))).add
      (.refl (A.nef.smul_mem (by positivity : (0 : ℝ) ≤ 4 * p) nz))).congr rfl (by rw [pow_g, (X.toFibre k.tied J).deg]; module))
        (by rw [pow_mul]; exact (sq_annihilates_cone ..).cone _)))
    (.of_pow (fades 2 (by simp) q₂.ends.1 (((dom_smul (a := 1) (c := 2 * m * (degrees E).2 / (2 * m * ((∫ σ, ψ σ) + 1))) s.slow ((abs_of_nonneg (by positivity)).trans_le
      (div_le_one_of_le₀ (by grw [under.2.choose_spec.2.1]) q.le))).add (dom_smul (a := 4 * p) (c := 2 * m * (degrees E).1) (.refl nz) ((abs_of_nonneg (by positivity)).trans_le
        (by linarith only [large, p.cast_nonneg (α := ℝ)])))).congr (by module) (by rw [pow_g, α.form_g, plane_apply, smul_smul, div_mul_cancel₀ _ q.ne']; module)) (sq_annihilates_cone ..)))
  have roof := ((second.low O).comp (coh_low O _ 0).some.hom fun a _ => (isoError_of_isIso ((GrMod.eval 𝒜 _ a).mapIso (coh_low O _ 0).some).hom).le).span_of_nearIso_on_window
    fun c => ⟨(X.spot _).inverts lies apart s.unit c, (X.spot _).inverts wide apart s.unit c⟩
  refine ⟨_, ⟨⟨_, (first.low O).mono le_rfl ?_, ⟨near.has, (roof.symm.trans near.roof).mono (by linarith only), fun n m => (near.irreg n m).trans ?_⟩, fun c => ?_⟩,
    fun θ m => (thick θ m).trans ?_⟩, ?_⟩
  iterate 2 rw [← sub_nonneg]; ring_nf; positivity
  · have := cost_twist_constant_pos r (β c)
    grw [len_low, len_le_row, row_le nef (dom c), (X.spot _).size_eq wide (4 * T * p), show Transport.size _ Z ≤ _ from size]; dsimp only
    grw [← (X.spot _).size_eq lies, (X.spot _).size_eq lies (4 * p), light.size, ← sub_nonneg]; ring_nf; positivity
  · have := m.1.trans (k.le m.1); dsimp only; rw [← sub_nonneg]; ring_nf; positivity
  obtain ⟨_, _, _, -, -, -, good, -⟩ := split.made
  have u := X.holds _ (X.toFibre k.tied J) s.mem rfl
  rw [isoClass_out]
  exact ⟨liesOn_low reg (u.cross ((on N (good N (by simp)).1).mono fun p _ => (X.spot _).mem.2 p) ((liesOn_iff u.nonneg).2 (.of_pow ⟨_, annihilates_ob_iff.2 (good N (by simp)).2⟩))),
    fun a δ φ v test x y => (value test x y).trans (by have := test.nonneg; grw [← l₂, mul_assoc C])⟩

end FormsAsCovers.Summit.Fibres.Finer
