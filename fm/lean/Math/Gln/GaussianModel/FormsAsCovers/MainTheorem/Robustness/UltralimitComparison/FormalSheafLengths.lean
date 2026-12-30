import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ProductLattices

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Model.Over Submodule
open FormsAsCovers.Blur.True (Polarised)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts late ev od)
open QuaternionForms (Rk Gauge move moveHom)
open scoped ENNReal
variable {P I K Ω : Type} [Divisors P] {d e k : ℕ} [NeZero e] {X : Summit.Model P d} {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ} [OpField K] {Y : Polarised K Unit e} {f : Y.F →ₒ X.self.Fn}
local notation "𝔽" => X.self.Fn

section
variable {c : LevelIndexing I} {R A : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)] {T : Limit R} {act : ∀ q, X.self.Fn →+* Module.End (R q) (A q)} {Γ}
  (h : Z.Holds f Y.tower Q) (L : Z.Lattices Q c T.𝒰 T.ℓ act Γ) (lat : Option (Fin k) → ℚ → ∀ q, Submodule (R q) (Fin k → A q)) (nil : ℚ → ∀ q, Submodule (R q) (A q))

variable (c act f) in
def fix (q : I) : Terms f →+* Module.End (R q) (A q) := (((act q).comp ev).comp od).comp ((Pi.evalRingHom _ (c.term q)).comp (Terms.seq f))

variable (c act) in
def rowSpan (S : Set (Row (Terms f) k Ω)) (t : ℚ) (q : I) : Submodule (R q) (Ω → A q) :=
  ⨆ x ∈ S, (lat x.src (t - x.deg) q).map (.pi fun ω => ∑ i, fix f c act q (x.q ω i) ∘ₗ .proj i)

namespace Widths.Lattices
abbrev body : Body (∀ q, R q) k Y := ⟨_, (L.ambient h).act.comp ev, fun r t => L.action.subs (lat r t), fun t => L.action.sub (nil t)⟩

theorem body_span {S : Set (Row (Terms f) k Ω)} (fin : S.Finite) (t) : (L.body h lat nil).span (Row.map (Terms.lim f) '' S) t = L.action.subs (rowSpan c act lat S t) := by
  unfold rowSpan
  simp only [Body.span, iSup_image, Action.subs, T.lim_biSup fin, Submodule.map_iSup, T.lim_map, ← map_comp]
  refine biSup_congr fun x _ => congrArg (map · _) (LinearMap.ext (T.cls_surjective.forall.2 fun v => funext fun ω => ?_))
  have e (z ξ) : (L.ambient h).act (ev (od (Terms.lim f z))) (L.action.far ξ) = L.action.far (T.map (fix f c act · z) ξ) :=
    .trans (congrArg (L.action.hom · _) (by
      change UltraPower.map late f _ = _
      rw [Grand.Variety.map_ev, Grand.Variety.map_oddEmbedding, ← Terms.mk_seq]; exact (congrArg ev (Blur.Steady.move_mk ..)).trans (Blur.Steady.move_mk ..)))
      (L.action.hom_far (ev <| od <| Terms.seq f z ·) ξ)
  refine (LinearMap.sum_apply ..).trans ((Finset.sum_congr rfl fun i _ => e (x.q ω i) (T.cls (v · i))).trans ?_)
  simp only [T.map_cls, ← map_sum]; exact congrArg (L.action.far <| T.cls ·) (funext fun q => by simp)

include L in
theorem rowSpan_near [Fintype Ω] (le : ∀ r t, T.len (lat r t) (fun q => pi .univ fun _ => c.row Q Γ t q) = 0) {S : Set (Row (Terms f) k Ω)} (fin : S.Finite)
    (good : ∀ x ∈ S, ∀ ω i, x.q ω i ∈ (Terms.good Z Q f).sec x.deg) (t) : T.len (rowSpan c act lat S t) (fun q => pi .univ fun _ => c.row Q Γ t q) = 0 := by
  unfold rowSpan
  simp only [← T.len_lim, T.lim_biSup fin, T.G.iSup_eq_zero] at le ⊢
  intro x m
  rw [T.lim_map]
  refine T.G.zero_trans (bot_unique ((T.G.map_le ..).trans (le ..).le)) ?_
  rw [← T.G.map_eq T.cols_injective, T.cols_pi]
  refine T.G.zero_trans (T.G.eq_zero (Y := pi .univ fun _ => T.G.closure (T.lim (c.row Q Γ t))) ?_) (by simp)
  rintro _ ⟨_, ⟨_, ⟨v, mv, rfl⟩, rfl⟩, rfl⟩ ω -
  refine Set.mem_of_eq_of_mem ((congrArg T.cls (funext fun q => by simp)).trans (map_sum T.cls (fun i q => fix f c act q (x.q ω i) (v q i)) .univ)) (Submodule.sum_mem _ fun i _ => ?_)
  have := (good x m ω i).2 ((L.move even).move odd) (t - x.deg)
  rw [add_sub_cancel] at this
  exact T.G.le_closure_iff.2 ((T.len_lim ..).trans this) (mem_map_of_mem fun q => ⟨_, mv q i trivial, rfl⟩)

theorem len_body (le : ∀ r t, T.len (lat r t) (fun q => pi .univ fun _ => c.row Q Γ t q) = 0) (le' : ∀ t, T.len (nil t) (c.row Q Γ t) = 0) (F : Formal (Terms f) k)
    (fin : F.gen.Finite ∧ F.rel.Finite) (good : ∀ x ∈ F.gen ∪ F.rel, ∀ ω i, x.q ω i ∈ (Terms.good Z Q f).sec x.deg) (t) : letI B := L.body h lat nil
    T.G (B.span (F.map (Terms.lim f)).gen t) (B.span (F.map (Terms.lim f)).rel t ⊔ pi .univ fun _ => B.nil t) =
      T.len (rowSpan c act lat F.gen t) fun q => rowSpan c act lat F.rel t q ⊔ pi .univ fun _ => nil t q := by
  have s := L.action.same_sub (nil t)
  rw [← (L.isEven t).limitSubmodule_eq_length (L.rowSpan_near lat le fin.1 (good · <| .inl ·) t) (null_le (L.rowSpan_near lat le fin.2 (good · <| .inr ·) t)
    (by simp [ultralimit_const_mul, le' t]) fun q => (T.ℓ q).sup_le_add ..)]
  refine (Same.of_eq (L.body_span h lat nil fin.1 t)).eq (((Same.of_eq (L.body_span h lat nil fin.2 t)).sup (D := pi .univ fun _ => (T.lim (nil t)).map L.action.far)
    ⟨by simp [s.2], by simp [s.1]⟩).trans (.of_eq ?_))
  simp only [Action.subs, T.lim_sup, Submodule.map_sup, T.cols_pi, map_pi]
end Widths.Lattices
end

theorem exists_comapScaledLengthModel {m : ℝ} (pos : 0 < m) {p : ScaledLengthModel Y → Prop} (h : ∀ᶠ μ in scaledLengthModels Y, p μ) : ∃ (μ : ScaledLengthModel Y) (J : ℕ), J * μ.ν = m ∧ p μ := by
  obtain ⟨⟨U, τ⟩, ⟨large, -⟩, h⟩ := (((sections Y.Lim).large.basis_sets.comap _).inf (Filter.atTop_basis.comap _)).eventually_iff.1 h
  obtain ⟨F, sub, count, k⟩ := Graded.eventually_large.1 large
  obtain ⟨J, small, z⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat m).mul_const (((max τ 0 : ℚ) : ℝ) ^ e)).eventually_lt_const (u := 1) (by simp)).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨π, is⟩ := exists_model (X := Y) (by positivity) (le_max_right τ 0) small sub count
  exact ⟨⟨is, fun _ => const_mem_generatedRing⟩, J, mul_div_cancel₀ _ (by positivity), h ⟨k _ subset_generatedRing, le_max_left τ 0⟩⟩

variable [Consts K X.self.Fn] (Z Q f) (c : LevelIndexing I) (𝒰 : Ultrafilter I) {S : I → Whole K X.self.Fn} (O : ∀ i, Set (S i).U) (base : ∀ i, Set (S i).Φ)

structure Widths.IsFree (m : ℝ) : Prop where
  holds : Z.Holds f Y.tower Q
  convex : Z.Reaches Q S
  dense (i a) : (S i).j a ∈ closure (base i)
  copy (i) (g : Laurent.Sym) : ∀ φ ∈ base i, g • φ ∈ base i
  relative : Z.IsRelative Q f c 𝒰 (fun i => ((S i).plain (O i) (Z.width c i)).bimodule) (fun D i => (S i).times (O i) (X.self.secs D)) m
  volumes : Z.Volumes Q c 𝒰 (fun D i => Rk ((S i).times (O i) (X.self.secs D)) ⊥) e (.ofReal m)

variable {R N A : I × ℕ → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)]
  (τ : ∀ q, Times (S q.1) (R q) (N q) (A q)) (T : Limit R) (M : Presentation Y.Lim (∀ q, R q) k) (null : Submodule (∀ q, R q) M.W)

structure Realises where
  ι : M.W →ₗ[∀ q, R q] T.Space N
  injective : Function.Injective ι
  const (a) : ∃ (ζ : ℕ → K) (φ : ∀ i, (S i).Φ), UltraPower.mk late ζ = value Y a ∧
    Filter.Tendsto (fun i => ‖φ i - move (S i).sites ((S i).j (move (S i).J (ev (ζ (c.term i)))))‖) (T.𝒰.map Prod.fst) (𝓝 0) ∧
      ∀ ξ, ι (M.const a ξ) = T.map (fun q => (τ q).y (φ q.1)) (ι ξ)
  V : Set Site
  (W nil : ∀ q, Submodule (R q) (N q))
  U : Option (Fin k) → ∀ q, Submodule (R q) (Fin k → N q)
  steady : IsSteady O τ T base ∅ W ∧ IsSteady O τ T base ∅ nil ∧ ∀ r, IsSteady O (τ · |>.pi (Fin k)) T base V (U r)
  le (q) : nil q ≤ W q ∧ ∀ r, U r q ≤ pi .univ fun _ => W q
  positive (q) {J} (v : Fin J → (S q.1).U) (w) :
    Rk (span _ (.range v)) ((S q.1).Φᵐᵒᵖ ∙ w) * T.ℓ q (W q) ⊥ ≤ T.ℓ q (⨆ l, (W q).map ((τ q).mul (v l))) ((τ q).mul w).range
  full (a) : ∀ ξ ∈ null, M.const a ξ ∈ null
  same : Same T.G (map ι ⊤) (T.lim W) ∧ Same T.G (null.map ι) (T.lim nil) ∧ ∀ r, Same T.G ((r.elim ⊤ (coeffs M)).map (ι.compLeft _)) ((T.lim (U r)).map T.cols)

variable {Z Q f c 𝒰 O base τ T M null} {m : ℝ} (h : Z.IsFree Q f c (T.𝒰.map Prod.fst) O base m) (nested : T.IsNested) (C : Realises c O base τ T M null)

include h in
theorem Widths.IsFree.tame (i a) :
    move (S i).sites ((S i).j (move (S i).J (ev (od a)))) ∈ closure (onFrames base i) := by
  let g : (S i).Φ →+* (S i).Φ := (moveHom (S i).sites).comp ((moveHom (S i).J).comp (ev.comp od))
  have mem (J) {φ} (m : φ ∈ base i) : move J φ ∈ base i := (QuaternionForms.exists_move_eq J φ).elim fun g e => e ▸ h.copy i g φ m
  rw [Diagonal.True.hom_move, Grand.Variety.map_ev, Grand.Variety.map_oddEmbedding]
  exact map_mem_closure (f := g) (AddMonoidHomClass.isometry_of_norm g (Grand.Variety.norm_hom g)).continuous (h.dense i a) fun φ m => ⟨mem _ (mem _ (mem _ (mem _ m))),
    QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (Grand.Variety.lies_range_odd_oddEmbedding φ)))⟩

variable (Z Q f c O base T m) in
abbrev Widths.Framing := Z.Frames Q c (fun i => ((S i).plain (O i) (Z.width c i)).bimodule) m f (T.𝒰.map Prod.fst) (onFrames base)

namespace Realises
variable (Q) in
abbrev lat (r : Option (Fin k)) := c.fst.row Q (lattice O (τ · |>.pi (Fin k)) C.V (C.U r))

include h nested

theorem lattices : Z.Lattices Q c.fst T.𝒰 T.ℓ (pairs Z c O τ).x (lattice O τ ∅ C.W) :=
  ((C.steady.1.volumes nested h.convex h.volumes).lattices (ENNReal.mul_ne_top (by simp) C.steady.1.finite) h.holds.nonneg ⟨h.relative.lattices.runs.1, h.relative.lattices.runs.2⟩
    fun {_ _ _ q} m => (τ q).maps_all m).1

theorem ultralimit_comparison {μ J} (F : Z.Framing Q f c O base T m μ J) :
    ((C.lattices h nested).body h.holds (C.lat Q) (c.fst.row Q (lattice O τ ∅ C.nil))).IsDirectSumOfModel T.G M null μ fun t l =>
      (C.lattices h nested).action.far ∘ₗ T.map (fun q => (τ q).mul (F.v t q.1 l)) ∘ₗ C.ι :=
  have runs := h.relative.lattices.runs
  F.ultralimit_comparison (p := pairs Z c O τ) (U := C.U) (ΓU := fun r => lattice O (τ · |>.pi (Fin k)) C.V (C.U r)) h.holds M null C.ι C.injective C.const (C.steady.1.spans nested h.convex h.volumes h.holds.nonneg runs)
    (C.steady.2.1.spans nested h.convex h.volumes h.holds.nonneg runs) (fun r => (C.steady.2.2 r).spans nested h.convex h.volumes h.holds.nonneg runs) (C.lattices h nested)
    C.steady.1.finite C.same.1 C.same.2.1 C.full C.same.2.2 (C.positive ·)

theorem len {M' : Presentation Y.Lim (∀ q, R q) k} {p} (onto : Onto M M' p) (ker : p.ker = null) (F : Formal (Terms f) k) (fin : F.gen.Finite ∧ F.rel.Finite)
    (good : ∀ x ∈ F.gen ∪ F.rel, 0 ≤ x.deg ∧ ∀ ω i, x.q ω i ∈ (Terms.good Z Q f).sec x.deg) (t) : letI span := rowSpan (f := f) (Ω := F.Ω) c.fst (pairs Z c O τ).x (C.lat Q)
    T.len (span F.gen (t - F.e)) (fun q => span F.rel (t - F.e) q ⊔ pi .univ fun _ => c.fst.row Q (lattice O τ ∅ C.nil) (t - F.e) q) =
      .ofReal (m * (F.map (Terms.lim f)).len M' T.G t) := by
  subst ker
  have rows : Rows ((F.map (Terms.lim f)).gen ∪ (F.map (Terms.lim f)).rel) := Set.image_union .. ▸
    ⟨(fin.1.union fin.2).image _, Set.forall_mem_image.2 fun x m => (good x m).imp_right fun g ω i => (g ω i).1⟩
  obtain ⟨μ, J, eq, mem, top⟩ := exists_comapScaledLengthModel h.relative.pos (rows.eventually.and (scaledLengthModels_top (t - F.e)))
  have tie := C.ultralimit_comparison h nested (h.relative.nonempty_frames h.holds h.tame μ eq).some
  rw [← (C.lattices h nested).len_body h.holds _ _ (fun r t => ?_) (fun t => ?_) F fin (fun x m => (good x m).2)]
  · rw [tie.len onto (fun x m => ⟨(rows.2 x m).1, mem x m⟩) (sub_le_iff_le_add.1 top), Formal.mdl_length_eq ?_ rows.1.countable μ mem top, ← eq, mul_assoc,
      ENNReal.ofReal_mul J.cast_nonneg, ENNReal.ofReal_natCast]
    refine ne_top_of_le_ne_top ?_ (by simpa [LinearMap.range_eq_top.2 onto.1] using T.G.map_le p ⊤ ⊥)
    rw [← T.G.map_eq C.injective, Submodule.map_bot, C.same.1.eq (.of_eq (T.lim_bot (V := N)).symm), T.len_lim]; exact C.steady.1.finite
  · exact (congrArg _ (funext fun q => (T.ℓ q).eq_zero (by simpa [LevelIndexing.row, lattice] using (τ q).prod_le_pi ((C.le q).2 r)))).trans ultralimit_const₂
  exact (congrArg _ (funext fun q => (T.ℓ q).eq_zero ((τ q).prod_mono le_rfl (C.le q).1))).trans ultralimit_const₂
end Realises
end FormsAsCovers.Summit.Robustness.Bridge
