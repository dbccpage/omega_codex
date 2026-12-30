import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.RationalityCriterion
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Configurations
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.Ultraproducts
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {I J : Type} [Finite J] {𝒰 : Ultrafilter I} {ψ : J → Profile G} {w ε : ℝ} {s : I → Set P}

theorem Ext.frequently_ultrapower₂ {S' : Surface (FieldUltrapower 𝒰 Ω) G (I → P)} (e : S.Ext S') (fr : S'.frames = e.frame '' S.frames)
    (K : ∀ T x ψ, (e.frame T).K x ψ = ulim 𝒰 fun i => T.K (x i) ψ) (h : ∀ i, ∃ᶠ x in S.generic, x ∈ s i) :
    ∃ᶠ x in S'.generic, ∀ i, x i ∈ s i := frequently_iff.2 fun {t} m => by
  obtain ⟨f, ⟨n, U, ψ, X, fit, eq⟩, ε, p, sub⟩ := S'.exists_isMeet m
  have := S'.nonempty
  obtain ⟨y, l⟩ := exists_lt_of_ciInf_lt (f := f) (lt_add_of_pos_right _ (half_pos p))
  choose T m r using fun a => fr ▸ (fit a).mem
  obtain rfl := funext r
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  have lim (x : I → P) : Tendsto (fun i => rk (Frame.block T ψ (x i) ⊓ X i)) 𝒰 (𝓝 (f x)) := by
    have _ (a) : HasLim fun i => (T a).K (x i) (ψ a) := .of_on (T a).countable fun _ => (T a).on_K ..
    simpa [eq, Frame.block, K] using tendsto_rk_ultralimit 𝒰 fun i => Lin.Sub.pi (fun a => (T a).K (x i) (ψ a)) ⊓ X i
  choose x a b using fun i =>
    ((h i).and_eventually (IsMeet.eventually_le ⟨n, T, ψ, X i, fun a => (e.fits_iff (m a)).1 (fit a), rfl⟩ (half_pos p))).exists
  exact ⟨x, sub x (by linarith [le_of_tendsto_of_tendsto' (lim x) ((lim y).add_const _) fun i => b i (y i)]), a⟩

theorem Ground.exists_turn (F : S.Ground) [h : F.Pointed] (p : 0 < w) (f : ∀ j, tsupport (ψ j) ⊆ S.nhd ∧ S.bound * (ψ j).peak ≤ w) (q : 0 < ε) :
    ∃ t > (0 : ℝ), ∀ U : Bool → Frame Ω G P, (∀ b, U b ∈ F.frames ∧ (U b).width = t * w ∧ (U b).space = ⊤) → ∃ Θ, F.const Θ ∧ IsPacking Θ ∧
      ∀ᶠ x in S.generic, ∀ j, dist (Θ.relImage ((U false).K x (t • ψ j))) ((U true).K x (t • ψ j)) < ε := by
  obtain ⟨Ω', _, _, _, P', _, S', e, v, c, fr, -⟩ := S.exists_var
  let u : S'.Var := ⟨e.ground F, v.pt, v.generic.anti ⟨fun _ _ _ ⟨X, _, r⟩ => c ▸ r ▸ e.emb.range_self X, fr ▸ (e.ground F).subset⟩⟩
  have : u.Pointed := ⟨e.tendsto_generic.frequently (h.out.mono fun _ => e.rational_iff.2)⟩
  obtain ⟨t, H, pos⟩ := ((u.frequently_nearIso_smul p (fun j => e.nhd_eq ▸ (f j).1) (fun j => e.bound_eq ▸ (f j).2)
    (half_pos q)).and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨t, pos, fun U k => ?_⟩
  have m (b) := F.subset (k b).1
  have n (b) : e.frame (U b) ∈ u.frames := ⟨_, (k b).1, rfl⟩
  have H := H _ (n false) _ (n true) ((e.width_eq (m _)).trans (k _).2.1) ((e.width_eq (m _)).trans (k _).2.1)
  simp only [e.space_eq (m _), (k _).2.2, e.emb.map_top] at H
  obtain ⟨_, ⟨Θ, c, rfl⟩, g, d⟩ := Turning.exists_turn u.rich H
  rw [Descent.Limit.isPacking_iff] at g
  refine ⟨Θ, c, Descent.Limit.isPacking_iff.2 ⟨e.emb.eq_iff.1 (by simpa using g.1), e.emb.eq_iff.1 (by simpa using g.2),
    e.emb.eq_iff.1 (by simpa using g.3), e.emb.eq_iff.1 (by simpa using g.4)⟩, eventually_all.2 fun j => ?_⟩
  have := (u.tendsto_dist (u.values_relImage (R := e.emb Θ) ⟨Θ, c, rfl⟩ (u.values_K (n false) (t • ψ j))) (u.values_K (n true) (t • ψ j))).comp
    e.tendsto_generic
  filter_upwards [this.eventually_lt_const ((Descent.Limit.turn_unit (L := Ω') .. ▸ d j).trans_lt (half_lt_self q))] with x l
  simpa only [Function.comp, e.K_eq (m _), ← e.emb.map_relImage, Emb.dist_eq] using l

theorem eventually_turn {k : SubField Ω} {small : Set (Profile G)} {Z : Set Site} {T : Set.Ioi (0 : ℝ) → Frame Ω G P}
    {U : Bool → Set.Ioi (0 : ℝ) → I → Frame Ω G P} (r : k.Rich) (m : small ∈ thin G) (c : Z.Countable) (p : 0 < w)
    (mem : ∀ t, T t ∈ S.frames ∧ (T t).width = t * w) (u : ∀ b t i, (T t).IsCopy (U b t i) ∧ (U b t i).space = ⊤ ∧ (U b t i).sites ⊆ Z)
    (dense : ∀ i, ∃ᶠ x in S.generic, x ∈ s i)
    (near : ∀ b t, ∀ α ∈ small, ∀ g : G, ∀ δ > 0, ∀ᶠ i in 𝒰, ∀ x ∈ s i, ∃ C, k C ∧ dist ((U b t i).K (g • x) (t.1 • α)) C < δ)
    (f : ∀ j, tsupport (ψ j) ⊆ S.nhd ∧ S.bound * (ψ j).peak ≤ w) (q : 0 < ε) : ∃ t, ∀ᶠ i in 𝒰, ∃ Θ, k Θ ∧ IsPacking Θ ∧
      ∃ᶠ x in S.generic, ∀ j, dist (Θ.relImage ((U false t i).K x (t.1 • ψ j))) ((U true t i).K x (t.1 • ψ j)) ≤ ε := by
  obtain ⟨S', e, emb, -, fr, K⟩ := S.exists_ultrapower₄ 𝒰
  choose V lim width _ using fun b t => Frame.exists_isLim 𝒰 (t := fun _ => 1) (T := U b t) (T t).width_pos
    (fun i => by simpa using (u b t i).1.width) c (fun i => (u b t i).2.2) one_pos (.of_forall fun i => by simp [(u b t i).2.1])
  have top (b t) : (V b t).space = ⊤ := by simp [(lim b t).space, (u b t _).2.1]
  have full (b t) : V b t ∈ S'.full.frames := have m := (mem t).1
    ⟨_, e.mem m, .of_ultralimit (T := fun _ => T t) (.of_forall fun i => (u b t i).1) ((T t).countable.mono (by simp))
      (c.mono (Set.iUnion_subset fun i => (u b t i).2.2)) (by rw [width, e.width_eq m]) (by simp [e.unit_eq m])
      (by simpa using (lim b t).tendsto_unit) (by simp [e.space_eq m, emb]) (lim b t).space
      fun x ψ => ⟨x, fun _ => ψ, K .., by simp [(lim b t).K]⟩⟩
  have _ (b t) (x : I → P) (ψ) : HasLim fun i => (U b t i).K (x i) ψ := (lim b t).hasLim_K x _
  have ext {s : I → Set P} (h : ∀ i, ∃ᶠ x in S.generic, x ∈ s i) : ∃ᶠ x in S'.full.generic, ∀ i, x i ∈ s i :=
    (Ext.ofFull S').tendsto_generic.frequently (e.frequently_ultrapower₂ fr K h)
  have := frequently_iff_neBot.1 (ext dense)
  have st (y) := Generation.stable_mem (P := I → P) (le_refl (k.upow 𝒰)) y
  obtain ⟨F, const, rat, frames⟩ := exists_ground (S := S'.full) (p := fun f => ∀ y : I → P, (∀ i, y i ∈ s i) → k.upow 𝒰 (f y)) (w := w)
    (l := S'.full.generic ⊓ 𝓟 {x | ∀ i, x i ∈ s i}) (r.upow 𝒰)
    ⟨fun c _ _ => c, fun a b y h => (st y).inf (a y h) (b y h), fun a b y h => (st y).sup (a y h) (b y h), fun g a y h => (st y).copy g (a y h),
      fun a y h => (st y).limit fun ε p => (a ε p).imp fun _ b => ⟨b.1 y h, b.2⟩⟩ inf_le_left
    (fun f a ε p => eventually_inf_principal.2 (.of_forall fun y h => ⟨_, a y h, by simpa using p.le⟩)) m
    fun t p => ⟨V true ⟨t, p⟩, full .., by simp [top], (width ..).trans (mem _).2, fun α a g y h => by
      simpa [(lim ..).K] using SubField.uprod_ultralimit_iff.2 fun δ d => (near true ⟨t, p⟩ α a g δ d).mono fun i n => n _ (h i)⟩
  have : F.Pointed := ⟨(ext dense).mono fun y h T m ψ => const ▸ rat T m ψ y h⟩
  obtain ⟨t, pos, H⟩ := F.exists_turn (ψ := ψ) p (by simpa [e.nhd_eq, e.bound_eq]) (half_pos q)
  obtain ⟨_, c, pack, H⟩ := H (V · ⟨t, pos⟩) fun b => ⟨frames _ (full ..) (by simp [top]) (by
    filter_upwards [(Scaling.tendsto_app_thin ⟨t⁻¹, .refl _, inv_pos.2 pos, .id _⟩).eventually m] with α a g y h
    have := SubField.uprod_ultralimit_iff.2 fun δ d => (near b ⟨t, pos⟩ _ a g δ d).mono fun i n => n _ (h i)
    rw [(lim ..).K]
    convert this using 3
    congr 1; ext u; simp [pos.le, pos.ne']; rfl), (width ..).trans (mem _).2, top ..⟩
  obtain ⟨R, _, terms, rfl⟩ := const ▸ c
  let bad (i) (x) := ¬∀ j, dist ((R i).relImage ((U false ⟨t, pos⟩ i).K x (t • ψ j))) ((U true ⟨t, pos⟩ i).K x (t • ψ j)) < ε / 2
  obtain ⟨x, a, b⟩ := ((ext (s := fun i => {x | (∀ᶠ y in S.generic, bad i y) → bad i x}) fun i =>
    frequently_imp_distrib.2 fun h => (eventually_const.1 h).frequently).and_eventually H).exists
  simp only [(lim ..).K, Divisor.real_one_smul, ← ultralimit_relImage] at b
  use ⟨t, pos⟩
  filter_upwards [eventually_all.2 fun j => (tendsto_dist_ultralimit 𝒰 _ _).eventually_lt_const (b j),
    Turning.eventually_packing r terms pack (half_pos q)] with i good ⟨Θ, c, pack, d⟩
  refine ⟨Θ, c, pack, Frequently.mono (fun h => a i h good) fun y l j => ?_⟩
  refine (dist_triangle ..).trans ((add_le_add ((GaussianFoundations.dist_relImage ..).trans (by simpa using d)) (l j).le).trans_eq (add_halves ε))

end SteinbergRankThree.Surface
