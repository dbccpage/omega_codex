import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.LimitAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenLimit

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests Tests.Sec
open Submodule (span)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {K K' M N : Type} [OpField K] [OpField K'] [AddCommGroup M] [AddCommGroup N] [Module Kᵐᵒᵖ M] [Module K'ᵐᵒᵖ N]

theorem Rk_transport (ψ : K ≃+* K') (f : M ≃+ N) (h : ∀ (a : K) x, f (MulOpposite.op a • x) = MulOpposite.op (ψ a) • f x) {X Y : Submodule Kᵐᵒᵖ M} {X' Y' : Submodule K'ᵐᵒᵖ N}
    (a : ∀ x, f x ∈ X' ↔ x ∈ X) (b : ∀ x, f x ∈ Y' ↔ x ∈ Y) : Rk X' Y' = Rk X Y := by
  have l := Rk_image_le ψ.toRingHom f.toAddMonoidHom h X fun x => (b x).2
  have k := Rk_image_le ψ.symm.toRingHom f.symm.toAddMonoidHom (fun _ _ => f.injective (by simp [h])) X' (Y := Y') (Y' := Y) fun x m => (b _).1 (by simpa)
  rw [Submodule.span_eq] at l k
  exact le_antisymm (l.trans' (Rk.mono_left (f.surjective.forall.2 fun x m => Submodule.subset_span ⟨x, (a x).1 m, rfl⟩)))
    (k.trans' (Rk.mono_left fun x m => Submodule.subset_span ⟨f x, (a x).2 m, f.symm_apply_apply x⟩))

def values : UltraPower (UltraPower (UltraPower K late) late) late ≃+* UltraPower K tripleUltrafilter :=
  (RingEquiv.ofBijective flatten₃ ⟨(injective_iff_map_eq_zero _).2 fun a e => by rw [← norm_eq_zero, ← norm_hom flatten₃, e, norm_zero],
    (UltraPower.mk_surjective _).forall.2 fun a => ⟨_, flatten₃_mk a⟩⟩).trans (MulSemiringAction.toRingEquiv 𝔖 _ regroup⁻¹)

theorem values_mk (a : I → K) : values (mk₃ a) = .mk tripleUltrafilter fun q => regroup⁻¹ • a q := (congrArg (regroup⁻¹ • ·) (flatten₃_mk a)).trans (UltraPower.smul_mk ..)

attribute [irreducible] values

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {r : ℝ} (pos : 0 < r) {D U V : P → ℝ} {Q R L : ∀ n, Val (X.E n) → ℝ}

def κ (q : I) : ℕ := (stage Y pos q.1).κ q.2.2

theorem κ_pos (q) : 0 < κ Y pos q := (stage Y pos q.1).κ_pos _

def pad (Q : ∀ n, Val (X.E n) → ℝ) (q : I) : Set Y.Fn := Y.embed '' (Y.variety q.1).pad (Q q.1) q.2.2

theorem finite_pad (Q q) : (pad Y Q q).Finite := ((Y.variety _).finite_pad ..).image _

theorem isStable (h : X.Near U Q) : IsStable Y.C tripleUltrafilter (κ Y pos) (pad Y Q) (r * X.vol U) := fun Λ p => tendsto_nhds.2 fun _ o m =>
  eventually_threefoldUltrafilter.2 (((tendsto_const_nhds.min ((h.tendsto.const_mul r).div_const Λ)).eventually (o.eventually_mem m)).mono fun n m => by
    have := (stage Y pos n).even _ (h.2 n) Λ p
    exact (tendsto_snd_pairFilter.eventually (this.eventually (o.mem_nhds (vol_stage Y pos (h.2 n) ▸ m)))).mono fun q m => by rwa [pad_stage] at m)

theorem isStable_odd_image₂ (h : X.Near U Q) : IsStable Y.C tripleUltrafilter (κ Y pos) (od '' pad Y Q ·) (r * X.vol U) := fun Λ p =>
  (isStable Y pos h Λ p).congr fun q => by rw [← excess_image_oddEmbedding (finite_pad Y Q q) Set.finite_empty, Set.image_empty]

def FreeAmbientModule : Type := Ambient Y.C Y.Fn tripleUltrafilter (κ Y pos)

instance : AddCommGroup (FreeAmbientModule Y pos) := inferInstanceAs (AddCommGroup (Ambient ..))
instance : Module Y.flat.Fn (FreeAmbientModule Y pos) := .compHom (Ambient Y.C Y.Fn tripleUltrafilter (κ Y pos)) (ev.comp (flatten₃ (F := Y.Fn)))
instance : Module Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos) := .compHom (Ambient Y.C Y.Fn tripleUltrafilter (κ Y pos)) (values (K := Y.C)).toRingHom.op

def raw : FreeAmbientModule Y pos ≃+ Ambient Y.C Y.Fn tripleUltrafilter (κ Y pos) := .refl _

instance : SMulCommClass Y.flat.Fn Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos) := ⟨fun s c v => smul_comm (ev (flatten₃ s)) (MulOpposite.op (values c.unop)) (raw Y pos v)⟩

def vec : (I → Y.Fn) →+ FreeAmbientModule Y pos := Ambient.mk ..

theorem smul_vec (a z : I → Y.Fn) : (mk₃ a : Y.flat.Fn) • vec Y pos z = vec Y pos fun q => ev (ev (a q)) * z q := by
  change ev (flatten₃ (mk₃ a)) • Ambient.mk Y.C tripleUltrafilter (κ Y pos) z = _
  rw [flatten₃_mk, ev_mk, Ambient.mk_smul]; rfl

theorem op_vec (a : I → Y.C) (z : I → Y.Fn) : MulOpposite.op (mk₃ a : Y.flat.C) • vec Y pos z = vec Y pos fun q => z q * emb Y.C Y.Fn (regroup⁻¹ • a q) := by
  change MulOpposite.op (values (mk₃ a)) • Ambient.mk Y.C tripleUltrafilter (κ Y pos) z = _
  rw [values_mk, Ambient.op_smul]; rfl

def sub (Z : Submodule (UltraPower Y.C tripleUltrafilter)ᵐᵒᵖ (Ambient Y.C Y.Fn tripleUltrafilter (κ Y pos))) : Submodule Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos) :=
  ⟨Z.toAddSubmonoid, fun c _ m => Z.smul_mem (.op (values c.unop)) m⟩

theorem exists_sub (Z : Submodule Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos)) : ∃ W, sub Y pos W = Z :=
  ⟨⟨Z.toAddSubmonoid, MulOpposite.op_surjective.forall.2 (values.surjective.forall.2 fun c _ m => Z.smul_mem (.op c) m)⟩, rfl⟩

theorem Rk_sub (Z W) : Rk (sub Y pos Z) (sub Y pos W) = Rk Z W := (Rk_transport values (raw Y pos) (fun _ _ => rfl) (fun _ => .rfl) fun _ => .rfl).symm

theorem saturated_sub {Z} (h : Saturated Z) : Saturated (sub Y pos Z) := fun W e => by
  obtain ⟨W, rfl⟩ := exists_sub Y pos W
  exact h ((Rk_sub Y pos ..).symm.trans e)

theorem saturated_bot : Saturated (⊥ : Submodule Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos)) := saturated_sub Y pos Ambient.saturated_bot

def pads (Q : ∀ n, Val (X.E n) → ℝ) : Submodule Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos) := sub Y pos (Ambient.of _ _ _ (od '' pad Y Q ·))

theorem saturated_pads (Q) : Saturated (pads Y pos Q) := saturated_sub Y pos (Ambient.saturated_lim _)

theorem Rk_pads (h : X.Near U Q) : Rk (pads Y pos Q) ⊥ = .ofReal (r * X.vol U) :=
  (Rk_sub Y pos _ ⊥).trans ((isStable_odd_image₂ Y pos h).Rk_of (κ_pos Y pos) fun _ => (finite_pad ..).image _)

theorem pads_le (h : X.Near U Q) (k : X.Near V R) (l : U ≤ V) : pads Y pos Q ≤ pads Y pos R := by
  have mono {Q R} (l : Q ≤ R) : pads Y pos Q ≤ pads Y pos R :=
    Ambient.lim_mono fun q => Submodule.span_mono (Set.image_mono (Set.image_mono (Set.image_mono ((Y.variety _).pad_mono (l _)))))
  exact (mono le_sup_left).trans ((saturated_pads Y pos R).eq_of_le (mono le_sup_right) bot_le
    (by rw [Rk_pads Y pos (h.sup k), Rk_pads Y pos k, sup_of_le_right l]) (by simp [Rk_pads Y pos k])).ge

def levels : (I → Y.Fn) →+ ∀ n, Level Y pos n := .mk' (fun z n => Ambient.mk _ _ _ fun q => z (n, q)) fun _ _ => funext fun _ => map_add ..

theorem exists_join : ∃ π : (∀ n, Level Y pos n) →+ FreeAmbientModule Y pos, ∀ z, π (levels Y pos z) = vec Y pos z := by
  have onto : Function.Surjective (levels Y pos) := fun v => by
    choose z e using fun n => Ambient.mk_surjective _ _ _ (v n)
    exact ⟨z.uncurry, funext e⟩
  exact ⟨(levels Y pos).liftOfSurjective onto ⟨vec Y pos, fun z e => Ambient.mk_eq_zero.2 fun S m =>
    eventually_threefoldUltrafilter.2 (.of_forall fun n => Ambient.mk_eq_zero.1 (congrFun e n) m)⟩, AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩

def join : (∀ n, Level Y pos n) →+ FreeAmbientModule Y pos := (exists_join Y pos).choose

variable {Y pos} {v : FreeAmbientModule Y pos} {w : ∀ n, Level Y pos n} {s : Y.flat.Ring}

theorem join_mk (z : ℕ → ℕ × ℕ → Y.Fn) : join Y pos (fun n => Ambient.mk _ _ _ (z n)) = vec Y pos z.uncurry := (exists_join Y pos).choose_spec z.uncurry

theorem exists_arrays (w : ∀ n, Level Y pos n) : ∃ z : ℕ → ℕ × ℕ → Y.Fn, (fun n => Ambient.mk _ _ _ (z n)) = w :=
  ⟨_, funext fun n => (Ambient.mk_surjective _ _ _ (w n)).choose_spec⟩

theorem smul_join (s : Y.flat.Ring) (w : ∀ n, Level Y pos n) : Y.flat.fn s • join Y pos w = join Y pos fun n => s n • w n := by
  obtain ⟨⟨z, rfl⟩, a, rfl⟩ := And.intro (exists_arrays w) (mk₂_surjective.comp_left s)
  simp only [Function.comp_apply, mk₂_smul, join_mk]
  exact smul_vec Y pos a.uncurry _

theorem mk_uncurry {K : Type} [OpField K] {a : ℕ → ℕ × ℕ → K} (e : UltraPower.mk late (UltraPower.mk iteratedPairUltrafilter ∘ a) = 1) : UltraPower.mk tripleUltrafilter a.uncurry = 1 := by
  rw [← map_one (UltraPower.mk _), UltraPower.mk_eq_mk] at e ⊢
  refine tendsto_nhds.2 fun S o m => (eventually_threefoldUltrafilter (p := fun q => ‖a q.1 q.2 - 1‖ ∈ S)).2 ((e.eventually (o.eventually_mem m)).mono fun n m => ?_)
  have := UltraPower.tendsto_rank iteratedPairUltrafilter (a n - 1)
  rw [map_sub, map_one] at this
  exact this.eventually (o.eventually_mem m)

theorem join_one {c : ℕ → Values Y.C} (e : UltraPower.mk late c = 1) : join Y pos (fun n => MulOpposite.op (c n) • w n) = join Y pos w := by
  obtain ⟨⟨z, rfl⟩, a, rfl⟩ := And.intro (exists_arrays w) ((UltraPower.mk_surjective iteratedPairUltrafilter).comp_left c)
  have := Ambient.op_smul (U := tripleUltrafilter) (κ := κ Y pos) a.uncurry z.uncurry
  rw [mk_uncurry e, MulOpposite.op_one, one_smul] at this
  simp only [Function.comp_apply, Ambient.op_smul, join_mk]
  exact this.symm

theorem mem_pads (q : ∀ n, IsPolytope (Q n)) : v ∈ pads Y pos Q ↔ ∃ w, (∀ n, w n ∈ level Y pos (Q n)) ∧ join Y pos w = v := by
  have this (n) : level Y pos (Q n) = Ambient.of _ _ _ fun q => od '' pad Y Q (n, q) :=
    ((stage Y pos n).Γ_eq (q n)).trans (congrArg _ (funext fun q => congrArg _ (pad_stage Y pos q.2)))
  simp only [this]
  refine ⟨fun ⟨z, m, e⟩ => ⟨_, fun n => ⟨z.curry n, fun q => m (n, q), rfl⟩, (join_mk z.curry).trans e⟩, ?_⟩
  rintro ⟨w, m, rfl⟩
  choose z m e using m
  exact ⟨z.uncurry, fun _ => m _ _, (join_mk z).symm.trans (congrArg _ (funext e))⟩

theorem terms_mem (q : X.Near U Q) (k : X.Near V R) (h : ∀ n, s n ∈ (Y.flat.variety n).𝒜 (Q n)) (m : v ∈ pads Y pos R) : Y.flat.fn s • v ∈ pads Y pos (Q + R) := by
  obtain ⟨w, i, rfl⟩ := (mem_pads k.2).1 m
  exact (mem_pads (q.add k).2).2 ⟨_, fun n => smul_mem_level (h n) (i n), (smul_join s w).symm⟩

variable (pos) in
abbrev times (a : Y.flat.Fn) : FreeAmbientModule Y pos →ₗ[Y.flat.Cᵐᵒᵖ] FreeAmbientModule Y pos := DistribSMul.toLinearMap _ _ a

theorem smul_mem_pads (q : X.Near U Q) (k : X.Near V R) (h : s ∈ Y.flat.all.sec U) (m : v ∈ pads Y pos R) : Y.flat.fn s • v ∈ pads Y pos (Q + R) := by
  have lim {V} (c : IsConvex V) := ENNReal.tendsto_ofReal (((X.tendsto_vol X.isConvex_first c).const_mul r).sub_const (r * X.vol V))
  have gap {U V Q R} {Z : Submodule Y.flat.Cᵐᵒᵖ (FreeAmbientModule Y pos)} (h : X.Near U Q) (k : X.Near V R) (l : Z ≤ pads Y pos Q) (e : Rk Z ⊥ = Rk (pads Y pos R) ⊥) :
      Rk (pads Y pos Q) Z = .ofReal (r * X.vol U - r * X.vol V) := by
    rw [ENNReal.ofReal_sub _ (mul_nonneg pos.le (vol_nonneg X k.1)), ← Rk_pads Y pos h, ← Rk.add_of_le l bot_le, e, Rk_pads Y pos k, ENNReal.add_sub_cancel_right (by simp)]
  simp only [sub_self, ENNReal.ofReal_zero] at lim
  refine saturated_pads Y pos _ (le_zero_iff.1 ((ge_of_tendsto ((lim k.1).add (lim (q.add k).1)) (eventually_mem_nhdsWithin.mono fun t (z : 0 < t) => ?_)).trans_eq (add_zero _)))
    (Submodule.mem_map_of_mem (f := times pos (Y.flat.fn s)) m)
  obtain ⟨N, n⟩ := X.exists_near (Divisors.smul_mem z.le X.isConvex_first)
  obtain ⟨τ, a, b, unit⟩ := Model.Over.exists_terms q n (by rw [vol_smul X X.isConvex_first z.le]; exact mul_pos (pow_pos z d) X.vol_first) h
  refine (Rk.triangle _ (((pads Y pos R).map (times pos (Y.flat.fn τ))).map (times pos (Y.flat.fn s))) _).trans (add_le_add ((Rk.map_le ..).trans
    ((Rk.mono_left (pads_le Y pos k (n.add k) (le_add_of_nonneg_left (smul_nonneg z.le X.first_nonneg)))).trans_eq ?_)) ?_)
  · exact gap (n.add k) k (Submodule.map_le_iff_le_comap.2 fun _ => terms_mem n k a) (by rw [Rk.map_bot, LinearMap.ker_eq_bot.2 unit.smul_bijective.1])
  refine (Rk.mono_left ?_).trans (gap (n.add (q.add k)) (q.add k) (pads_le Y pos (q.add k) (n.add (q.add k)) (le_add_of_nonneg_left (smul_nonneg z.le X.first_nonneg))) rfl).le
  rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩
  have := terms_mem (q.add n) k b m
  rwa [map_mul, mul_smul, add_comm Q, add_assoc] at this

theorem null_of_join (q : X.Near U Q) (m : ∀ n, w n ∈ level Y pos (Q n)) (e : join Y pos w = 0) : ModuleUltraproduct.mk (Values Y.C) w = 0 := by
  simp only [fun n => (stage Y pos n).Γ_eq (q.2 n)] at m
  choose z m k using m
  obtain rfl := funext k
  refine ModuleUltraproduct.mk_eq_zero.2 (ENNReal.tendsto_nhds_zero.2 fun ε p => ?_)
  obtain ⟨η, -, p, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
  obtain ⟨s, p, small⟩ := exists_pos_mul_lt (ENNReal.ofReal_pos.1 p) (2 * (r * X.vol U) + 4)
  filter_upwards [eventually_threefoldUltrafilter.1 ((Ambient.mk_eq_zero.1 ((join_mk z).symm.trans e)).eventually_lt_const p),
    ((((q.tendsto.const_mul r).const_mul 2).add_const 4).mul_const s).eventually_le_const small] with n size small
  let Z := (stage Y pos n).variety
  obtain ⟨y, null, h⟩ := exists_share (K := Y.C) (U := iteratedPairUltrafilter) (κ := (Z.κ ·.2)) (A := fun i => od '' Z.pad (Q n) i.2) (v := Z.vol (Q n))
    (fun Λ p => (((stage Y pos n).even _ (q.2 n) Λ p).comp tendsto_snd_pairFilter).congr fun i =>
      (excess_image_oddEmbedding (Z.finite_pad ..) Set.finite_empty).symm.trans (by rw [Set.image_empty])) (Z.κ_pos ·.2) (fun _ => (Z.finite_pad ..).image _) ENNReal.toReal_nonneg
  refine le_trans (Rk.mono ((Submodule.span_singleton_le_iff_mem ..).2 (Ambient.mk_mem fun i => Submodule.mem_span_singleton_self (z n i)))
    ((Ambient.lim_sup_comap_ideal_le null).trans Ambient.of_empty.le)) ((Ambient.Rk_lim_le (((h s p).and size).mono fun i h => h.1 _ (m n i) h.2)).trans ?_)
  grw [vol_stage Y pos (q.2 n), small, le]

theorem koszul_pads {x : ∀ n, Fin (d + 1) → Cen (Y.flat.variety n)} (h : ∀ n, IsParams _ (L n) (x n)) (l : X.Near V L) (q : X.Near U Q) {c : Finset (Fin (d + 1)) → FreeAmbientModule Y pos}
    (m : ∀ S, c S ∈ pads Y pos (Q + S.card • L)) (z : ∀ S, ∑ i ∈ S, RamanujanBound.Koszul.sign i S • Y.flat.fn (x · i) • c (S.erase i) = 0) :
    ∃ b : _ → FreeAmbientModule Y pos, (∀ S, b S ∈ pads Y pos (Q + Finset.card S • L)) ∧ ∀ S, ∑ i ∈ S, RamanujanBound.Koszul.sign i S • Y.flat.fn (x · i) • b (S.erase i) = c S := by
  have poly (j : ℕ) := (q.add (Tower.near_nsmul (T := Y.tower) l j)).2
  have ev (c : _ → ∀ n, Level Y pos n) (S : Finset _) :
      ∑ i ∈ S, RamanujanBound.Koszul.sign i S • Y.flat.fn (x · i) • join Y pos (c (S.erase i)) = join Y pos fun n => RamanujanBound.Koszul.d (x n) (c · n) S := by
    simp only [RamanujanBound.Koszul.d_apply, ← Finset.sum_fn, map_sum, smul_join, ← map_zsmul]; rfl
  replace m S := (mem_pads (poly _)).1 (m S)
  choose y m e using m
  obtain rfl := funext e
  obtain ⟨a, o, k⟩ := ModuleUltraproduct.exists_one_all (V := Values Y.C) (x := fun S n => RamanujanBound.Koszul.d (x n) (y · n) S) (X := fun _ _ => ⊥) fun S => by
    rw [null_of_join (q.add (Tower.near_nsmul (T := Y.tower) l S.card)) (fun n => ?_) ((ev y S).symm.trans (z S))]
    · exact zero_mem _
    rw [RamanujanBound.Koszul.d_apply]
    exact sum_mem fun i k => zsmul_mem ((congrArg (level Y pos) (show L n + (Q n + (S.erase i).card • L n) = Q n + S.card • L n by
      rw [← Finset.card_erase_add_one k]; module)).le
      (smul_mem_level ((h n).mem i) (m (S.erase i) n))) _
  choose b mb w using fun n => exactMod_of_params (N := level Y pos) (exactFrom (stage Y pos n).variety) smul_mem_level (l.2 n) (h n) (q.2 n) 0 le_rfl
    (MulOpposite.op (a n) • y · n) (fun S => Submodule.smul_mem _ _ (by rw [zero_add]; exact m S n))
    fun S => (map_koszul (DistribSMul.toAddMonoidHom (Level Y pos n) (MulOpposite.op (a n))) (x := x n) (y := x n) (fun i v => (smul_comm (x n i).1 _ v).symm) (y · n) S).symm.trans (k n S)
  exact ⟨fun S => join Y pos (b · S), fun S => (mem_pads (poly _)).2 ⟨_, fun n => by simpa only [zero_add] using! mb n S, rfl⟩,
    fun S => (ev (fun S n => b n S) S).trans (.trans (congrArg _ (funext fun n => (sub_eq_zero.1 (w n S)).symm)) (join_one o))⟩

end FormsAsCovers.Summit.Free
