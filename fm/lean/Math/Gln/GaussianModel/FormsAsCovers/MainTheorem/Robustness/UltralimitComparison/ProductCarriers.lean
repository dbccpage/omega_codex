import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.BasePreservedSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankBracket

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Topology Model.Over Submodule
open FormsAsCovers.Blur.True (Polarised)
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (emb Consts late ev od)
open QuaternionForms (Rk Gauge move moveHom)
open scoped ENNReal
variable {P I K Ω Λ β : Type} [Fintype β] [DecidableEq β] [Divisors P] {d e k : ℕ} [NeZero e] {X : Summit.Model P d} [OpField K] {Y : Polarised K Unit e} [Ring Λ]
local notation "𝔽" => X.self.Fn

structure IsSum (M : Presentation Y.Lim Λ k) (N : β → Presentation Y.Lim Λ k) (p : M.W ≃ₗ[Λ] ∀ b, (N b).W) : Prop where
  const (c ξ b) : p (M.const c ξ) b = (N b).const c (p ξ b)
  rel (r ξ) : ξ ∈ M.rel r ↔ ∀ b, (fun i => p (ξ i) b) ∈ (N b).rel r

theorem IsSum.map_spans {M : Presentation Y.Lim Λ k} {N : β → _} {p} (h : IsSum M N p) (π) (A : Set (Row Y.Lim k Ω)) (t) :
    (spans M π A t).map (.pi fun b => (.proj b ∘ₗ p.toLinearMap).compLeft Ω) = pi .univ fun b => spans (N b) π A t := by
  let ι (b) := p.symm.toLinearMap ∘ₗ .single Λ (N · |>.W) b
  have const (b c ξ) : ι b ((N b).const c ξ) = M.const c (ι b ξ) := p.injective (funext fun a => by obtain rfl | ne := eq_or_ne a b <;> simp [ι, h.const, *])
  have rel {b r ξ} (m : ξ ∈ (N b).rel r) : ι b ∘ ξ ∈ M.rel r := (h.rel ..).2 fun a => by obtain rfl | ne := eq_or_ne a b <;> simp [ι, ← Pi.zero_def, *]
  have onto (b) : Onto M (N b) (.proj b ∘ₗ p.toLinearMap) := ⟨fun ξ => ⟨ι b ξ, by simp [ι]⟩, (h.const · · b),
    fun r => le_antisymm (map_le_iff_le_comap.2 fun ξ m => (h.rel r ξ).1 m b) fun ξ m => ⟨_, rel m, funext (by simp [ι])⟩⟩
  have into (b) (r : Option (Fin k)) : r.elim ⊤ (coeffs (N b)) ≤ (r.elim ⊤ (coeffs M)).comap ((ι b).compLeft _) := r.rec le_top fun r => iSup₂_le fun c l => by
    rintro _ ⟨ξ, m, rfl⟩; exact mem_iSup_of_mem c (mem_iSup_of_mem l ⟨_, rel m, funext fun _ => (const ..).symm⟩)
  refine le_antisymm (map_le_iff_le_comap.2 fun ξ m b _ => ((onto b).spans π A t).le ⟨ξ, m, rfl⟩) (iSup_map_single.ge.trans (iSup_le fun b => map_le_iff_le_comap.2 (iSup₂_le ?_)))
  rintro x i _ ⟨ξ, m, rfl⟩
  refine ⟨_, mem_iSup_of_mem x (mem_iSup_of_mem i ⟨_, into b _ m, rfl⟩), funext₂ fun a ω => ?_⟩
  obtain rfl | ne := eq_or_ne a b <;> simp [ι, Layer.lin, h.const, *]

theorem IsSum.len {M : Presentation Y.Lim Λ k} {N : β → _} {p} (h : IsSum M N p) {G : Gauge Λ} (fin : ∀ b, G (⊤ : Submodule Λ (N b).W) ⊥ ≠ ∞) {F : Formal Y.Lim k}
    (rows : Rows (F.gen ∪ F.rel)) (t) : ENNReal.ofReal (F.len M G t) = ∑ b, .ofReal (F.len (N b) G t) := by
  let φ : (F.Ω → M.W) →ₗ[Λ] ∀ b, F.Ω → (N b).W := .pi fun b => (.proj b ∘ₗ p.toLinearMap).compLeft _
  have eq (π A t) : (spans M π A t).map φ = pi .univ fun b => spans (N b) π A t := h.map_spans π A t
  obtain ⟨μ, mem, top⟩ := (rows.eventually.and (scaledLengthModels_top (t - F.e))).exists
  have all : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ := by
    rw [← G.map_eq (f := p.toLinearMap) p.injective, Submodule.map_top, p.range, Submodule.map_bot, ← pi_top .univ, ← pi_univ_bot, G.pi]; simpa
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 μ.is.comes.pos).ne' (by simp)).1 ?_
  simp only [Finset.mul_sum, ← ENNReal.ofReal_mul μ.is.comes.pos.le, ← Formal.mdl_length_eq all rows.1.countable μ mem top, ← fun b => Formal.mdl_length_eq (fin b) rows.1.countable μ mem top]
  simp only [SubquotientModule₂.len, SubquotientModule₂.part]
  rw [← G.map_eq (f := φ) fun _ _ e => funext fun ω => p.injective (funext (congrFun₂ e · ω)), ← G.pi]
  refine congrArg₂ G.of (SetLike.coe_injective ?_) (eq ..)
  simp only [map_coe, coe_pi, ← Set.piMap_image_univ_pi]
  rw [← coe_pi, ← eq, map_coe, Set.image_image, Set.image_image]
  exact Set.image_congr fun _ _ => funext₂ fun _ _ => h.const ..

variable [Consts K X.self.Fn]

namespace Times
variable {S : Whole K X.self.Fn} {R N A G B 𝒮 : Type} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] (τ : Times S R N A) (O : Set S.U) (V : Set Site)
  [AddCommGroup G] [Ring B] [SetLike 𝒮 B] {𝒜 : G → 𝒮}

variable (X 𝒜) in
structure _root_.FormsAsCovers.Summit.Robustness.Bridge.Sectional where
  val : B →+* 𝔽
  deg : G →+ P → ℝ
  mem {g x} : x ∈ 𝒜 g → val x ∈ X.self.secs (deg g)

variable (ρ : Sectional X 𝒜) (half : S.J = even) (base : β → G)

def sheaf (U : β → Submodule R N) : Sub 𝒜 ((τ.act odd).comp ρ.val) where
  row g := ⨆ b, τ.prod O (S.J '' (even '' (even '' V))) (U b) (ρ.deg (g - base b))
  stable _ _ _ m := iSup_le fun b => (τ.maps (move_mem_sections_of_mem odd (ρ.mem m)) ((Grand.Variety.lies_range_odd_oddEmbedding _).mono
    (half ▸ (Grand.Variety.disjoint_halves.mono_left (Set.image_subset_range ..)).subset_compl_left))).trans (comap_mono (le_iSup_of_le b (τ.prod_mono (by simp))))

theorem sheaf_coker (ℓ : Gauge R) (U : β → Submodule R N) {a b x} (m : x ∈ 𝒜 (b - a)) : letI F := (τ.sheaf O V ρ half base U).row
    ℓ (F a) ⊥ ≠ ∞ → ℓ (F b) ((F a).map (τ.act odd (ρ.val x))) + .ofReal ‖ρ.val x‖ * ℓ (F a) ⊥ ≤ ℓ (F b) ⊥ := fun fin => by
  refine (add_le_add le_rfl ((HasRoom.corner (k := X.self.C) (T := ∅) ℓ ⟨odd, by simp⟩ (τ.act odd) fun c _ => ?_).2 fin _ ((OpField.lies _).mono (by simp)))).trans
    (ℓ.add_of_le (map_le_iff_le_comap.2 ((τ.sheaf O V ρ half base U).stable m)) bot_le).le
  change (τ.sheaf O V ρ half base U).row a ≤ ((τ.sheaf O V ρ half base U).row a).comap (τ.act odd (emb _ _ c))
  exact iSup_le fun b => (τ.maps (move_mem_sections_of_mem odd (emb_const_mem_sections c)) ((Grand.Variety.lies_range_odd_oddEmbedding _).mono
    (half ▸ (Grand.Variety.disjoint_halves.mono_left (Set.image_subset_range ..)).subset_compl_left))).trans (comap_mono (le_iSup_of_le b (τ.prod_mono (by simp))))

abbrev carrier (f : Y.F →ₒ 𝔽) (term : ℕ) (U : β → Option (Fin k) → Submodule R (Fin k → N)) (nil : β → Submodule R N) : Carrier 𝒜 R (Bridge.Terms f) k where
  V := A
  fn := (τ.act odd).comp ρ.val
  fix := ((((τ.act S.J).comp ev).comp ev).comp od).comp ((Pi.evalRingHom _ term).comp (Terms.seq f))
  comm _ _ := DFunLike.congr_fun (Commute.map (x := move odd _) (y := move S.J _) (half ▸ (Grand.Variety.evenEmbedding_apart_oddEmbedding ..).commute.symm) τ.x).eq.symm
  lat r := (τ.pi (Fin k)).sheaf O V ρ half base (U · r)
  nil := τ.sheaf O ∅ ρ half base nil

def Takes (U' U : Submodule R N) (a : 𝔽) : Prop := (∀ g : Sym, g • a = a) ∧ ∀ u ∈ O, U'.map (τ.mul (S.ρ (S.x a) u)) ≤ U.map (τ.mul u)

variable {τ O} in
theorem prod_le_of_takes {T D D' U U'} {C : Set 𝔽} (room : HasRoom T) (takes : ∀ a ∈ C, τ.Takes O U' U a)
    (split : X.self.secs D' ≤ ⨆ a ∈ C, (X.self.secs D).map (Grand.Variety.lmul _ a)) : τ.prod O T U' D' ≤ τ.prod O T U D := span_le.2 <| by
  rintro _ ⟨s, m, off, u, i, ξ, j, rfl⟩
  obtain ⟨J, eq⟩ := room.exists_range
  obtain ⟨s, rfl⟩ := Diagonal.True.exists_eq_move (eq ▸ off)
  replace m : s ∈ X.self.secs D' := (QuaternionForms.exists_move_eq J s).elim fun g e => by simpa [e] using smul_mem_sections_of_mem g⁻¹ m
  refine iSup_induction _ (motive := fun s => τ.mul (S.ρ (S.x (moveHom J s)) u) ξ ∈ τ.prod O T U D) (SetLike.le_def.1 (split.trans iSup_subtype'.le) m) ?_
    (by simp [-QuaternionForms.moveHom_apply]) fun _ _ a b => by simpa [-QuaternionForms.moveHom_apply] using add_mem a b
  rintro ⟨a, k⟩ _ ⟨s, m, rfl⟩
  obtain ⟨ζ, l, e⟩ := (takes a k).2 u i ⟨ξ, j, rfl⟩
  refine subset_span ⟨_, move_mem_sections_of_mem J m, (QuaternionForms.lies_move J (OpField.lies s)).mono (by simp [eq]), u, i, ζ, l, ?_⟩
  change _ = τ.mul (S.ρ (S.x (moveHom J (a * s))) u) ξ
  rw [((Lies.of_fixed (S := ∅) (takes a k).1).apart (OpField.lies s) (by simp)).commute.eq, map_mul (moveHom J), τ.x_mul, e, τ.x_mul, τ.x_mul, map_mul,
    show moveHom J a = a from (QuaternionForms.exists_move_eq J a).elim fun g e => e.trans ((takes a k).1 g)]; rfl
end Times

variable {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ} {f : Y.F →ₒ X.self.Fn} {c : LevelIndexing I} {S : I → Whole K X.self.Fn} {O : ∀ i, Set (S i).U} {tame : ∀ i, Set (S i).Φ} {m : ℝ}

omit [Consts K X.self.Fn] in
abbrev Widths.Holds.good (h : Z.Holds f Y.tower Q) : Robustness.Terms (Bridge.Terms f) Y :=
  ⟨Terms.lim f, Bridge.Terms.good Z Q f, fun _ => le_antisymm (Set.image_subset_iff.2 fun _ => And.left) fun _ => h.exists_good⟩

section
variable {R N A : I × ℕ → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (N q)] [∀ q, Module (R q) (N q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (R q) (A q)]
  {τ : ∀ q, Times (S q.1) (R q) (N q) (A q)} {T : Limit R} (h : Z.IsFree Q f c (T.𝒰.map Prod.fst) O tame m) (nested : T.IsNested)
include h nested

theorem IsSteady.same {V U} (k : IsSteady O τ T tame V U) {t : ℚ} {Γ : ∀ q, Submodule (R q) (A q)} (low : 0 < t → ∀ q, c.fst.row Q (lattice O τ V U) t q ≤ Γ q)
    (high : T.len Γ (fun _ => ⊥) ≤ .ofReal m * T.len U (fun _ => ⊥) * .ofReal (max (t : ℝ) 0 ^ e)) : Same T.G (T.lim (c.fst.row Q (lattice O τ V U) t)) (T.lim Γ) := by
  have L := (k.spans nested h.convex h.volumes h.holds.nonneg h.relative.lattices.runs).lattices
  have size := ((k.volumes nested h.convex h.volumes).lattices (ENNReal.mul_ne_top (by simp) k.finite) h.holds.nonneg L.runs L.maps).2 t
  have len (Γ : ∀ q, Submodule (R q) (A q)) : T.G (T.lim Γ) ⊥ = T.len Γ fun _ => ⊥ := by rw [← T.len_lim, T.lim_bot]
  refine same_of_le ?_ ((len _).trans_ne (L.finite t)) ((len _).trans_le (high.trans ((len _).trans size).ge))
  obtain p | p := le_or_gt t 0
  exacts [bot_unique ((T.G.anti_right bot_le).trans (((len _).trans size).trans (by simp [p, NeZero.ne e])).le), T.G.eq_zero (T.lim_mono (low p))]

omit h [NeZero e] in
theorem IsSteady.len_le {β : Type} [Finite β] {V W r} (k : IsSteady O τ T tame V W) {D : I → P → ℝ} (convex : ∀ i, IsConvex (D i) ∧ (S i).reach (Diagonal.secs X (D i)))
    (rank : ulim (T.𝒰.map Prod.fst) (fun i => Rk ((S i).times (O i) (X.self.secs (D i))) ⊥) ≤ .ofReal m * .ofReal r) {U : β → ∀ q, Submodule (R q) (N q)}
    {deg : β → I × ℕ → P → ℝ} (split : ∀ a, ∀ᶠ q in T.𝒰, ∃ F : Set 𝔽, (∀ s ∈ F, (τ q).Takes (O q.1) (U a q) (W q) s) ∧
      X.self.secs (deg a q) ≤ ⨆ s ∈ F, (X.self.secs (D q.1)).map (Grand.Variety.lmul _ s)) :
    T.len (fun q => ⨆ a, lattice O τ V (U a) (deg a q) q) (fun _ => ⊥) ≤ .ofReal m * T.len W (fun _ => ⊥) * .ofReal r := by
  have high : ∀ᶠ q in T.𝒰, ⨆ a, lattice O τ V (U a) (deg a q) q ≤ lattice O τ V W (D q.1) q :=
    (Filter.eventually_all.2 split).mono fun _ k => iSup_le fun a => let ⟨_, x, y⟩ := k a; Times.prod_le_of_takes ((hasRoom_even _).image _) x y
  refine (ultralimit_mono (high.mono fun q => (T.ℓ q).mono_left)).trans (le_trans (le_of_eq ?_) ((mul_le_mul_left rank _).trans (mul_right_comm ..).le))
  have := k.finite
  simp only [Limit.len, nested.ulim, fun i => k.flat i (convex i)] at this ⊢
  exact ultralimit_eq_iff_tendsto.2 (ENNReal.Tendsto.mul (tendsto_ultralimit₂ ..) (.inr this) (tendsto_ultralimit₂ ..) (.inr (ne_top_of_le_ne_top (by finiteness) rank)))
end

variable {r : ℕ} {L : I × ℕ → Ranks.Stage r} [∀ q, Gauged (L q).c.R] {T : Limit (L · |>.c.R)}
  {N A : I × ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module (L q).c.R (N q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (L q).c.R (A q)]
  {τ : ∀ q, Times (S q.1) (L q).c.R (N q) (A q)} {M : β → Presentation Y.Lim (∀ q, (L q).c.R) k} {null : ∀ b, Submodule (∀ q, (L q).c.R) (M b).W}
  (C : ∀ b, Realises c O tame τ T (M b) (null b)) (ρ : ∀ q, Sectional X (L q).𝒜) (ω : ∀ q, (L q).G) (base : β → ∀ q, (L q).G)

variable (Q m) in
structure AreRows : Prop where
  le (q) : Q (c.idx q.1) ≤ (ρ q).deg (ω q)
  smul (q) (t : ℝ) : (ρ q).deg (t • ω q) = t • (ρ q).deg (ω q)
  nil_le (t : ℚ) (b) : T.len (fun q => ⨆ a, lattice O τ ∅ (C a).nil ((ρ q).deg (degree ω base t b q - base a q)) q) (fun _ => ⊥) ≤
    .ofReal m * T.len (C b).nil (fun _ => ⊥) * .ofReal (max (t : ℝ) 0 ^ e)
  lat_le (j) (t : ℚ) (b) : T.len (fun q => ⨆ a, lattice O (τ · |>.pi (Fin k)) (C b).V ((C a).U j) ((ρ q).deg (degree ω base t b q - base a q)) q) (fun _ => ⊥) ≤
    .ofReal m * T.len ((C b).U j) (fun _ => ⊥) * .ofReal (max (t : ℝ) 0 ^ e)

theorem gap_eq (gauge : ∀ q, T.ℓ q = Gauged.gauge) (U U' : ∀ q, Submodule (L q).c.R (A q)) : gap T.𝒰 U U' = T.G (T.lim U) (T.lim U') :=
  (tendsto_ultralimit₂ ..).limsup_eq.trans (by simp only [T.len_lim, Limit.len, gauge])

namespace AreRows
variable {C ρ ω base} (rows : AreRows Q m C ρ ω base) (h : Z.IsFree Q f c (T.𝒰.map Prod.fst) O tame m) (nested : T.IsNested) (half : ∀ i, (S i).J = even) {V : Set Site}
  (sites : ∀ b, (C b).V = V)

variable (C ρ base f V) in
abbrev carrier (q : I × ℕ) := (τ q).carrier (O q.1) V (ρ q) (half _) (base · q) f (c.term q.1) (fun b r => (C b).U r q) (C · |>.nil q)

theorem degree_sub (t a : ℚ) (b q) : degree ω base t b q - (a : ℝ) • ω q = degree ω base (t - a) b q := by simp only [degree, Rat.cast_sub, sub_smul, add_sub_right_comm]

include rows

theorem low {t : ℚ} (p : 0 < t) (b q) : (t : ℝ) • Q (c.idx q.1) ≤ (ρ q).deg (degree ω base t b q - base b q) := by
  rw [add_sub_cancel_right, rows.smul]; exact smul_le_smul_of_nonneg_left (rows.le q) (by positivity)

include h nested

theorem same_nil (t b) : Same T.G (T.lim (c.fst.row Q (lattice O τ ∅ (C b).nil) t)) (T.lim fun q => (carrier f C ρ base half V q).nil.row (degree ω base t b q)) :=
  (C b).steady.2.1.same h nested (fun p q => le_iSup_of_le b ((τ q).prod_mono (rows.low p b q))) (rows.nil_le t b)

theorem nil {a s} (good : s ∈ h.holds.good.good.sec a) (t b) : letI B := carrier f C ρ base half V
    T.G (T.lim fun q => ((B q).nil.row (degree ω base (t - a) b q)).map ((B q).fix s)) (T.lim fun q => (B q).nil.row (degree ω base t b q)) = 0 := by
  have runs := h.relative.lattices.runs
  have L : Z.Lattices Q c.fst T.𝒰 T.ℓ (pairs Z c O τ).x (lattice O τ ∅ (C b).nil) :=
    (((C b).steady.2.1.volumes nested h.convex h.volumes).lattices (ENNReal.mul_ne_top (by simp) (C b).steady.2.1.finite) h.holds.nonneg ⟨runs.1, runs.2⟩
      fun {_ _ _ q} m => (τ q).maps_all m).1
  have := (T.len_lim ..).trans (good.2 ((L.move even).move odd) (t - a))
  rw [add_sub_cancel, T.lim_map] at this
  rw [T.lim_map]; exact (((rows.same_nil h nested half (V := V) (t - a) b).map _).eq (rows.same_nil h nested half (V := V) t b)).symm.trans this

include sites

theorem same_lat (r t b) : Same T.G (T.lim ((C b).lat Q r t)) (T.lim fun q => ((carrier f C ρ base half V q).lat r).row (degree ω base t b q)) := by
  obtain rfl := sites b
  exact ((C b).steady.2.2 r).same h nested (fun p q => le_iSup_of_le b (Times.prod_mono _ (rows.low p b q))) (rows.lat_le r t b)

theorem same_span {B : Set (Row (Bridge.Terms f) k Ω)} (fin : B.Finite) (a t b) :
    Same T.G (T.lim (rowSpan c.fst (pairs Z c O τ).x ((C b).lat Q) B (t - a))) (T.lim fun q => ((carrier f C ρ base half V q).span (ω q) a B).row (degree ω base t b q)) := by
  unfold rowSpan
  simp only [Carrier.span, Sub.sum_row, Sub.map_row, T.lim_biSup fin, T.lim_map]
  exact .iSup fun x => .iSup fun _ => ((rows.same_lat h nested half sites x.src _ b).trans
    (.of_eq (congrArg T.lim (funext fun q => congrArg (Sub.row _) (by rw [degree_sub, sub_sub]))))).map _

theorem same_bot {F : Formal (Bridge.Terms f) k} (fin : F.rel.Finite) (t b) :
    Same T.G (T.lim fun q => rowSpan c.fst (pairs Z c O τ).x ((C b).lat Q) F.rel (t - F.e) q ⊔ pi .univ fun _ => c.fst.row Q (lattice O τ ∅ (C b).nil) (t - F.e) q)
      (T.lim fun q => ((carrier f C ρ base half V q).bot (ω q) F).row (degree ω base t b q)) := by
  simp only [Carrier.bot, Sub.row_sup, T.lim_sup, Sub.pi_row, Sub.twist_row, degree_sub]
  have := rows.same_nil h nested half (V := V) (t - F.e) b
  have pi {U U' : ∀ q, Submodule (L q).c.R (A q)} (z : T.G (T.lim U) (T.lim U') = 0) :
      T.G (T.lim fun q => pi .univ fun _ : F.Ω => U q) (T.lim fun q => pi .univ fun _ => U' q) = 0 := by
    rw [← T.G.map_eq T.cols_injective, T.cols_pi, T.cols_pi, T.G.pi, z]; simp
  exact (rows.same_span h nested half sites fin F.e t b).sup ⟨pi this.1, pi this.2⟩

theorem carriers_formal_lengths {b M' p} (onto : Onto (M b) M' p) (ker : p.ker = null b) {F : Formal _ k} (gen : h.holds.good.Good F.gen) (rel : h.holds.good.Good F.rel) (t) :
    letI B := carrier f C ρ base half V
    T.G (T.lim fun q => ((B q).top (ω q) F).row (degree ω base t b q)) (T.lim fun q => ((B q).bot (ω q) F).row (degree ω base t b q)) =
      .ofReal (m * (F.map (Terms.lim f)).len M' T.G t) :=
  ((rows.same_span h nested half sites gen.1 F.e t b).eq (rows.same_bot h nested half sites rel.1 t b)).symm.trans
    ((T.len_lim ..).trans ((C b).len h nested onto ker F ⟨gen.1, rel.1⟩ (fun x => Or.rec (gen.2 x) (rel.2 x)) t))
end AreRows

end FormsAsCovers.Summit.Robustness.Bridge
