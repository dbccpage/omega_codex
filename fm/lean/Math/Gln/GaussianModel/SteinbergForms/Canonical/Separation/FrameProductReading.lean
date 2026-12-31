import Gln.GaussianModel.SteinbergForms.Canonical.Separation.ThinFibreGeneration
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SingleFibreTarget
import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α P : Type} [Finite ι] [Finite κ] [Finite α] {S : Set Site} {θ t : ℝ} {M N N' : K.Mod κ}

theorem right_product (f : K.Map ι α) (X) (o : On S f.graph) (x : Lies S X := by sites) (m : Lies Sᶜ M := by sites) : (f.right κ).act (M ⊡ X) = M ⊡ f.act X := by
  rw [product_comm M, product_comm M, ← act_product (U := Sᶜ) f X M m (by simpa) (by simpa)]
  simp only [reindex_eq_map, ← act_ofMat, ← act_comp]; congr 1; ext; simp

theorem mem_right_preact (f : K.Map ι α) {x} : x ∈ (f.right κ).submodulePreimage (N.left α) ↔ ∀ j, (fun k => sub.onMap f (fun i => x (k, i)) j) ∈ N := by
  rw [mem_preact, Hom.onMap_right]; simp

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] (Y : Fibre n K) {w : Fin 2 → ℝ} {D E : Filling.Divisor n} {H I : Y.Pt → K.Mod κ}
set_option linter.unusedSectionVars false

def upon (w E) (N : K.Mod κ) := ((Y.gauss.jet (std n w) E).right κ).submodulePreimage (N.left _)

def lift (w) (N : K.Mod κ) := upon Y w (std n 1) N ⊓ upon Y w (std n w) N

variable {Y}

@[gcongr] theorem lift_mono (l : N ≤ N') : lift Y w N ≤ lift Y w N' := by unfold lift upon; gcongr

@[simp] theorem twist_lift : twist t (lift Y w N) = lift Y w (twist t N) := by simp [lift, upon, ← preact_twist]

theorem mem_lift {x} : x ∈ lift Y w N ↔ ∀ E ∈ [std n 1, std n w], ∀ j, (fun k => sub.onMap (Y.gauss.jet _ E) (fun i => x (k, i)) j) ∈ N := by
  simp only [lift, upon, Lin.Sub.mem_inf, mem_right_preact, List.forall_mem_cons]; simp

theorem lift_inf : lift Y w (N ⊓ N') = lift Y w N ⊓ lift Y w N' := by ext; simp only [Lin.Sub.mem_inf, mem_lift]; grind

theorem product_le_lift {X} (i : X ≤ ball 0) (l : Y.sites ⊆ S) (x : Lies S X := by sites) (m : Lies Sᶜ M := by sites) : M ⊡ X ≤ lift Y w M := by
  refine le_inf ?_ ?_ <;> refine act_le_iff.1 ((right_product _ X (On.mono (Y.gauss.on_jet ..) l)).trans_le (le_trans (b := M ⊡ ball 0) ?_ (by simp))) <;>
    exact product_mono_right ((act_mono _ i).trans ((jet_le_lat (std_toric w) _).trans (lat_le_ball _))) (.symm ⟨S, Lies.act x (On.mono (Y.gauss.on_jet ..) l), m⟩)

theorem ball_le_lift : ball θ ≤ lift Y w (ball θ ⊔ N) := by
  simpa using (product_le_lift (Y := Y) (w := w) (M := ball θ) le_rfl le_rfl).trans (lift_mono (le_sup_left (b := N)))

theorem jets_le {X} (i : X ≤ ball 0) : ((Y.gauss.jet (std n w) E).right κ).act X ≤ (lat (Y.gauss.jets E)).right κ := by
  grw [i, ← ball_right, act_right, jet_le_lat (std_toric w)]

theorem dep_over {X} (i : X ≤ ball 0) : dep θ X (upon Y w E (ball θ ⊔ N)) = dep θ (((Y.gauss.jet _ E).right κ).act X) (N.left _) := by
  rw [dep_act (by grw [jets_le le_rfl, lat_le_ball]; simp) i, upon, left_sup, ball_left]

theorem dep_over_le {X} (h : Weighs Y H N) (k : Weighs Y I N') (p : 0 < θ) (i : X ≤ ball 0) (l : X ≤ upon Y w E N) :
    dep θ X (upon Y w E (ball θ ⊔ N')) ≤ rk (Y.frame E) * Y.gauss.mean fun y => dep θ (H y) (I y) :=
  (dep_over i).trans_le (h.dep_le k p E (by grw [jets_le i, lat_le_sub]) (act_le_iff.2 l))

variable (Y w) in
def bound := rk (Y.frame (std n 1)) + rk (Y.frame (std n w))

theorem bound_pos : 0 < bound Y w := add_pos_of_pos_of_nonneg (Y.rk_frame_pos Filling.Divisor.ample_std) (rk_nonneg _)

theorem dep_lift_le {X} (h : Weighs Y H N) (k : Weighs Y I N') (p : 0 < θ) (i : X ≤ ball 0) (l : X ≤ lift Y w N) :
    dep θ X (lift Y w (ball θ ⊔ N')) ≤ bound Y w * Y.gauss.mean fun y => dep θ (H y) (I y) := by
  have b := le_inf_iff.1 (ball_le_lift (Y := Y) (w := w) (θ := θ) (N := N'))
  grw [lift, ← sup_eq_right.2 b.1, ← sup_eq_right.2 b.2, dep_inf, inf_le_left, dep_over_le h k p i (l.trans inf_le_left), dep_over_le h k p i (l.trans inf_le_right), bound, add_mul]

theorem std_le {v} (l : v ≤ w) : std n v ≤ std n w := sub_nonneg.1 (map_sub (std n) w v ▸ Filling.Divisor.std_nonneg (sub_nonneg.2 l))

theorem dep_thin (k : Weighs Y I N) (p : 0 < θ) (l : 1 ≤ w) (i : M ≤ ball 0) (o : Lies Y.sitesᶜ M) :
    dep θ (M ⊡ img Y (std n 1) _ 1) (upon Y w (std n 1) (ball θ ⊔ N)) = rk (Y.frame (std n 1)) * Y.gauss.mean fun y => dep θ M (I y) := by
  have := lies_img (Y := Y) (std_le l)
  rw [dep_over (product_le_ball i (ToricFrameIntegralForm.one (std_toric 1) (std_toric w) (std_le l)).le_ball), right_product _ _ (Y.gauss.on_jet ..), img_eq (.one (std_le l)), ← act_comp,
    Y.gauss.jet_one (std_le l), ← Y.gauss_lattice, Y.gauss.onto le_rfl, height_toric (std_toric 1), neg_zero, twist_zero, k.dep_const p _ i o]

variable {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {F : Framed Y V pt} {ψ : Cell G}

structure Side (F : Framed Y V pt) (w : Fin 2 → ℝ) (T : Set Site) where
  g : Equiv.Perm Site
  ample : (std n w).Ample
  countable : T.Countable
  apart : Disjoint Y.sites T
  subset : g '' Y.sites ⊆ T
  fix : ∀ s ∉ Y.sites ∪ T, g s = s
  spare : (T \ g '' Y.sites).Infinite

variable (F) in
theorem exists_side : ∃ T : Set Site, T.Countable ∧ ∀ w, (std n w).Ample → Nonempty (Side F w T) := by
  obtain ⟨R, l, c, i⟩ := (show Y.sitesᶜ.Infinite from fun h => Set.not_countable_univ (by simpa using Y.countable.union h.countable)).exists_subset_countable_infinite
  obtain ⟨g, d, f⟩ := Maass.Hall.exists_exchange Y.countable c
  rw [← g.image_symm_eq_preimage, Set.disjoint_union_left] at *
  have t := (Y.countable.image g.symm).union c
  exact ⟨_, t, fun w a => ⟨g.symm, a, t, d.1.union_right (Set.subset_compl_iff_disjoint_left.1 l), Set.subset_union_left,
    fun s m => g.symm_apply_eq.2 (f s (by simp_all)).symm, i.mono (Set.subset_sdiff.2 ⟨Set.subset_union_right, d.2⟩)⟩⟩

namespace Side
variable {T : Set Site} (σ : Side F w T)

def Z (ψ y) := perm σ.g (kern F (std n w) ψ y)

theorem on_Z (ψ y) : On T (σ.Z ψ y) := On.mono (On.image (on_kern ..) _) σ.subset

theorem reads (ψ) : Reads Y (σ.Z ψ) (value Y (σ.Z ψ)) := by
  have a := F.approx (𝓕 := {Y.gauss.mean}) (by simp; infer_instance) (fun _ m => F.algebraic m ψ) σ.ample
  have r := HodgeMetricFramesVote.Approx.reads (.of_spanned fun _ p => (a.spanned p).imp fun _ k => k.copy σ.g) σ.countable σ.apart fun _ => On.mono (On.image (F.on ..) _) σ.subset
  suffices ∃ X, Reads Y (σ.Z ψ) X from Classical.epsilon_spec this
  simp +unfoldPartialApp only [Z, kern, Lin.Map.preimage, relPreimage, Hom.map_map, Hom.map_inf, Hom.map_comap]
  exact .intro _ <| ((r.comap _).inf (.const (On.compl (On.mono (On.image (on_one le_rfl) _) σ.subset) σ.apart))).map _

theorem lies_move (o : Lies Tᶜ M) : Lies Y.sitesᶜ (move σ.g M) := Lies.mono (Lies.image o _) <| by
  rintro _ ⟨s, m, rfl⟩ k
  by_cases h : s ∈ Y.sites
  exacts [σ.apart.ne_of_mem k (σ.subset ⟨s, h, rfl⟩) rfl, h (σ.fix s (not_or_intro h m) ▸ k)]

def null (θ : ℝ) (ψ) := lift Y (w + 1) (ball θ ⊔ sub (value Y (σ.Z ψ)))

theorem lies_null : Lies (Y.sites ∪ T) (σ.null θ ψ) := by
  have := (σ.reads ψ).on σ.countable (σ.on_Z ψ)
  refine Class.inf _ ?_ ?_ <;> exact lies_preact (Class.HasMap.right (On.inl (Y.gauss.on_jet ..))) (Class.left _ (by sites))

structure View where
  ψ : Cell G
  m : K.Sub (Fin (Y.dim (std n w)))
  on : On T m
  rk_le : rk m ≤ ν F ψ
  exc_eq (y) : exc ⊤ (σ.Z ψ y) = ν F ψ

namespace View
variable {σ} (v : σ.View)

def err (θ : ℝ) := Y.gauss.mean fun y => dep θ (ball 0) (lat v.m ⊔ sub (σ.Z v.ψ y))

def times (X : K.Mod κ) := (sub v.m).tens X

theorem times_eq {X : K.Mod κ} (o : Lies Tᶜ X) : v.times X = lat v.m ⊡ X := by have := v.on; exact (lat_product).symm

@[gcongr] theorem times_mono (l : M ≤ N) : v.times M ≤ v.times N := by unfold times tens; gcongr

theorem times_le (l : M ≤ ball t) : v.times M ≤ ball t := inf_le_right.trans (by grw [l]; simp)

theorem len_times (o : Lies Tᶜ M) (u : Lies Tᶜ N) (b : M ≲ N) : len (v.times M) (v.times N) = rk v.m * len M N := by
  have := v.on; rw [v.times_eq o, v.times_eq u, len_product_right _ _ _ b, fibreRank_lat]

@[simp] theorem twist_times : twist t (v.times M) = v.times (twist t M) := by simp [times, tens]

theorem times_inf : v.times (M ⊓ N) = v.times M ⊓ v.times N := by simp only [times, tens, right_inf, inf_inf_distrib_left (Lin.Sub.left ..)]

theorem times_sup (o : Lies Tᶜ M) (u : Lies Tᶜ N) : v.times (M ⊔ N) = v.times M ⊔ v.times N := by
  have := v.on; rw [v.times_eq o, v.times_eq u, v.times_eq (by sites), product_sup]

theorem dep_times (o : Lies Tᶜ M) (u : Lies Tᶜ N) : dep θ (v.times M) (v.times N) = rk v.m * dep θ M N := by
  rw [dep, dep, ← v.len_times (by sites) (by sites) (torsion inf_le_right le_sup_left), v.times_sup (by simp) u,
    ← len_inf_of_le (Y := v.times M ⊓ ball 0) (W := (sub v.m).left κ) (inf_le_left.trans inf_le_left), sup_comm, sup_inf_assoc_of_le _ (show v.times N ≤ _ from inf_le_left), sup_comm]
  simp only [times, tens, right_inf, ball_right, inf_assoc, inf_comm (ball θ)]

theorem split (p : 0 ≤ θ) {M} (i : M ≤ ball 0) (y) : dep θ M (sub (σ.Z v.ψ y)) = θ * ν F v.ψ - dep θ (ball 0) (M ⊔ sub (σ.Z v.ψ y)) := by
  rw [← v.exc_eq y, ← dep_ball p, dep_split i i (sub _)]; ring

theorem le_rk (p : 0 ≤ θ) : θ * ν F v.ψ - θ * rk v.m ≤ v.err θ := Y.gauss.mean.const_le fun y => by
  have := dep_mono (θ := θ) (le_refl (lat v.m)) (bot_le (a := sub (σ.Z v.ψ y)))
  rw [v.split p (lat_le_ball _), dep_eq (lat_le_ball _), sup_bot_eq, len_lat_ball _ p] at this; linarith

theorem faithful {A : Y.Pt → K.Sub Unit} {B} (a : Reads Y A B) (o : ∀ y, On Tᶜ (A y)) (p : 0 < θ) :
    dep θ (v.times (ball 0) ⊓ lift Y (w + 1) (ball θ ⊔ sub (value Y (σ.Z v.ψ) ⊔ B.pow _)))
      (v.times ((Y.gauss.jet _ (std n (w + 1))).submodulePreimage (ball θ ⊔ sub (B.pow _)))) ≤ rk (Y.frame (std n (w + 1))) * v.err θ := by
  have := v.on; have := σ.apart; have := σ.on_Z v.ψ
  have l : v.times (ball 0) ≤ lift Y (w + 1) (lat v.m) := (v.times_eq (by simp)).trans_le (product_le_lift le_rfl le_rfl)
  have i := (inf_le_left (b := lift Y (w + 1) (ball θ ⊔ sub (value Y (σ.Z v.ψ) ⊔ B.pow _)))).trans (v.times_le (le_refl (ball 0)))
  refine le_trans ?_ ((dep_over_le ((Weighs.const (by sites)).inf ((Weighs.ball θ).sup ((σ.reads v.ψ).sup a.pow).weighs)) a.pow.weighs p i
    (((inf_le_inf_right _ l).trans lift_inf.ge).trans inf_le_right)).trans (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono fun y => ?_) (rk_nonneg _)))
  · refine (dep_le_add ..).trans (add_le_of_nonpos_right (dep_of_le ?_).le)
    refine fun x ⟨⟨⟨m, _⟩, k⟩, _⟩ => mem_right_sup ⟨m.1, mem_right.2 fun i => ?_⟩
    have e {ι : Type} [Finite ι] : ball θ ⊔ sub (B.pow ι) = (ball θ ⊔ sub B).pow ι := by simp [pow_sup]
    rw [sup_eq_right.2 (ball_le_lift.trans inf_le_right), e] at k
    rw [mem_preact, e]; exact mem_pow.2 fun j => mem_pow.1 ((mem_right_preact _).1 k j) i
  have k := dep_inf (θ := θ) (lat v.m) (sub (σ.Z v.ψ y ⊔ (A y).pow _)) (sub (⊥ ⊔ (A y).pow _))
  rw [inf_eq_right.2 (by gcongr; simp), dep_sup_ball, dep_pad p.le (o y), dep_pad (A := σ.Z v.ψ y) p.le (o y), v.split p.le (lat_le_ball _), dep_eq (lat_le_ball _)] at k
  simp only [show sub (⊥ : K.Sub (Fin (Y.dim (std n w)))) = ⊥ by simp, sup_bot_eq, bot_sup_eq, len_lat_ball _ p.le] at k
  have := (excess_le_rk₂ ⊤ (A y)).trans (rk_le_one _)
  nlinarith [exc_nonneg ⊤ (A y), mul_le_mul_of_nonneg_left v.rk_le p.le, dep_nonneg θ (ball 0) (lat v.m ⊔ sub (σ.Z v.ψ y))]

theorem faithful_null (p : 0 < θ) : dep θ (v.times (lat (Y.frame _)) ⊓ σ.null θ v.ψ) ⊥ ≤ rk (Y.frame (std n (w + 1))) * v.err θ := by
  refine (dep_le_add ..).trans ((add_le_of_nonpos_right (dep_of_le ?_).le).trans ((v.faithful .bot (by simp) p).trans' (dep_mono (by grw [lat_le_ball]; simp [null]) le_rfl)))
  have b : ball θ ≤ (Y.gauss.jet (std n (w + 1)) (std n (w + 1))).submodulePreimage (ball θ) := act_le_iff.1 (act_ball_le ((jet_le_lat (std_toric _) _).trans (lat_le_ball _)) θ)
  refine le_sup_of_le_left (le_trans (b := (above Y.gauss (std n (w + 1)) θ).right _) ?_ (by grw [above_gauss (std_toric _), lat_le_ball]; simp))
  rw [Cover.Points.above_eq _ le_rfl, right_inf]
  exact inf_le_left.trans (inf_le_inf (inf_le_left.trans (inf_le_right.trans (by grw [lat_le_sub]))) (sup_le (by grw [← b]; simp) (inf_le_right.trans (by simp))))

end SteinbergForms.Canonical.Labels.Side.View
