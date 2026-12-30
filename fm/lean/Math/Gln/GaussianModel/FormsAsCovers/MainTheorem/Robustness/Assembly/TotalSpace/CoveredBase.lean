import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.CountableScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.UncoveredBases
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Halves
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom Counted
open Grand.Variety hiding Term
open Grand.Limit (IsConvex majorant Divisors)
open Robustness.Covers (HomogeneouslyGeneratedBase nearIn)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

section
variable {P P' : Type} [Divisors P] [Divisors P'] {d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

theorem _root_.FormsAsCovers.Summit.Robustness.Covers.HomogeneouslyGeneratedBase.exists_closed {𝓐} (U : HomogeneouslyGeneratedBase X 𝓐) : ∃ V : HomogeneouslyGeneratedBase X 𝓐, range V.ι = range U.ι ∧
    ∀ a, (∀ {G : Type} [OpField G] (j Δ : X.F →ₒ G), (∀ f, U.Has f 0 → Δ f = j f) → Δ a = j a) → V.Has a 0 := by
  let Has (f w) := ∀ {G : Type} [OpField G] (j Δ : X.F →ₒ G) (t : AddChar U.E G), (∀ (g : Laurent.Sym) φ, g • t φ = t φ) → (∀ ⦃f w⦄, U.Has f w → Δ f = j f * t w) → Δ f = j f * t w
  have has {f w} (h : U.Has f w) : Has f w := fun _ _ _ _ k => k h
  exact ⟨⟨⟨U.E, Has, U.exp, (has <| U.const ·), (has <| U.scalar · ·), fun n => (U.bases n).mono fun _ h b m => (h b m).imp fun _ => has,
      fun j t fix free => (U.lift j t fix free).imp fun Δ k _ _ h => h j Δ t fix k⟩, U.F, U.ι, U.consts, U.unit, U.isUnit, U.narrow, U.pair,
    fun J f w h _ _ j Δ t fix k => (QuaternionForms.exists_move_eq J f).elim fun g e => by rw [e, map_smul, map_smul, h j Δ t fix k, smul_mul', fix],
    U.le.trans (field_mono fun _ => .imp fun _ => .imp_left has)⟩, rfl, fun a h _ _ j Δ t _ k => by simpa using h j Δ fun f z => by simpa using k z⟩

def Half.AveragingModelData.widen {K : Type} [OpField K] {e π Q far} {h : Half X X' π} {Y : Blur.True.Polarised K Unit e} (B : h.AveragingModelData Y Q far) {U} (cv : IsConvex U) (z : 0 ≤ U)
    (low : ∃ C > (0 : ℝ), ∃ j, h.Below U (C • π (Q j))) : h.AveragingModelData Y Q far :=
  letI Z : Robustness.Bridge.Widths X' far := ⟨(B.Z.W · + U), fun j => le_add_of_le_of_nonneg (B.Z.low j) z, fun _ _ l => add_le_add (B.Z.mono l) le_rfl, fun j => Divisors.add_mem (B.Z.convex j) cv⟩
  have gen {ε N} (p : 0 < ε) (k : B.Z.Gen ε 0 N) : Z.Gen ε 0 N := k.imp_right fun k => k.mono fun j =>
    have l := smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (a := B.Z.W j) z) p.le; .weaken le_rfl l (add_le_add le_rfl l)
  { B with
    Z
    holds := { B.holds with
      base c η p := gen p (B.holds.base c η p), le j := le_add_of_le_of_nonneg (B.holds.le j) z, pads ε p := (B.holds.pads ε p).mono fun _ => .imp fun _ => .imp_left (gen p) }
    pad q p := (B.pad q p).mono fun _ => gen p
    narrow := let ⟨⟨a, p, narrow⟩, b, q, i, low⟩ := And.intro B.narrow low
      ⟨_, add_pos p q, fun m => let ⟨j, l⟩ := narrow m; ⟨max j i, (l.add low).trans (.of_le ((add_le_add (smul_le_smul_of_nonneg_left (B.holds.mono (le_max_left j i)) p.le)
        (smul_le_smul_of_nonneg_left (B.holds.mono (le_max_right j i)) q.le)).trans (add_smul ..).ge))⟩⟩ }

variable (X) in
abbrev lined (𝓐 : Set X.F) : Subring X.line.F := Diagonal.True.field (old X '' 𝓐 ∪ range (new X))

theorem mem_lined_of_mem_field {𝓐 a} (m : a ∈ Diagonal.True.field 𝓐) : old X a ∈ lined X 𝓐 := map_mem_field _ (fun _ m => subset_field _ (.inl ⟨_, m, rfl⟩)) m

theorem lineBase_le (B : Fibred 𝓖 X Unit) {𝓐} (h : range (emb B.Ω X.F) ⊆ Diagonal.True.field 𝓐) : range (emb B.line.Ω X.line.F) ⊆ lined X 𝓐 :=
  range_subset_iff.2 (mem_field_line (Line.rational X.k B.Ω ℚ) (emb B.line.Ω X.line.F) (fun q => subset_field _ (.inr ⟨q, (B.line_new q).symm⟩))
    fun a => mem_of_eq_of_mem (B.emb_lineBase_eq_line_inclusion a) (mem_lined_of_mem_field (h ⟨a, rfl⟩)))

variable {B : Fibred 𝓖 X Unit} {B' : Fibred 𝓖 X' Unit} {π : P' → P} {K : Kind X'} (k : Core B B' () π K) {𝓐 : Set X'.F} (le : 𝓐 ⊆ range (@emb k.Λ X'.F _ _ k.consts))
include le

theorem Core.lined_le : (lined X' 𝓐 : Set X'.line.F) ⊆ range (@emb k.line.Λ X'.line.F _ _ k.line.consts) :=
  Subset.trans (field_mono (union_subset_union_left _ (image_mono le))) k.fibred.range_large.ge

theorem Core.eventually_near (copy : ∀ g : Laurent.Sym, ∀ a ∈ 𝓐, g • a ∈ 𝓐) (small : ∀ a, k.change.hom (emb B.Ω X.F a) ∈ Diagonal.True.field 𝓐)
    (gen : range (emb B'.Ω X'.F) ∪ range B'.T.z ⊆ Diagonal.True.field (𝓐 ∪ range (k.change.hom <| B.T.z ·))) {D} {ε : ℝ} (c : IsConvex D) (z : 0 ≤ D) (p : 0 < ε) :
    ∀ᶠ f in nearIn (range (@emb k.Λ X'.F _ _ k.consts)) D, ∃ a ∈ Diagonal.True.field 𝓐, ‖f - a‖ ≤ ε := by
  let _ := k.consts
  have const : range (emb X'.k X'.F) ⊆ Diagonal.True.field 𝓐 := range_subset_iff.2 fun a => k.tower a ▸ small _
  obtain ⟨Ω, _, j, e⟩ := exists_subfield _ (swaps_range X'.k X'.F) const copy
  let _ : Consts Ω X'.F := ⟨j⟩
  replace e : range (emb Ω X'.F) = _ := e
  replace const := const.trans e.ge
  replace le : range (emb Ω X'.F) ⊆ range (emb k.Λ X'.F) := e.le.trans (field_le (isSub_range (emb k.Λ X'.F).toRingHom) le)
  have : Serves Ω X'.F := ((swaps_range X'.k X'.F).mono const).serves (.id _)
  have : Serves k.Λ X'.F := ((swaps_range X'.k X'.F).mono (const.trans le)).serves (.id _)
  refine (Robustness.Covers.eventually_descends (Ω := Ω) (L := k.Λ) c z p fun q => ((B'.near c (half_pos q)).and (Model.systems_finite _)).mono fun _ h _ m _ p =>
    (k.product.descends (isAmenable 𝓖 B.two) const le k.fibred.rat (fun i => (B.values i).map k.change.hom (forall_mem_range.2 (e.ge <| small ·)))
      (h.1.right (under_of_span (Subset.trans (field_le (isSub_field _) ?_) Submodule.subset_span))) h.2 p m).trans_eq (by ring)).mono fun _ => .imp fun _ => .imp_left (e.le ·)
  rw [← union_assoc]
  exact union_subset (gen.trans (field_mono (union_subset_union ((subset_field _).trans e.ge) subset_union_left)))
    (iUnion_subset fun _ => range_subset_iff.2 fun s => subset_field _ (.inr (.inr (mem_iUnion.2 ⟨(), s, k.factor s⟩))))

theorem Core.near_line (copy : ∀ g : Laurent.Sym, ∀ a ∈ 𝓐, g • a ∈ 𝓐) (small : ∀ a, k.change.hom (emb B.Ω X.F a) ∈ Diagonal.True.field 𝓐)
    (gen : range (emb B'.Ω X'.F) ∪ range B'.T.z ⊆ Diagonal.True.field (𝓐 ∪ range (k.change.hom <| B.T.z ·))) {D} {ε : ℝ} : IsConvex D → 0 ≤ D → 0 < ε →
    ∀ᶠ f in nearIn (range (@emb k.line.Λ X'.line.F _ _ k.line.consts)) D, ∃ a ∈ lined X' 𝓐, ‖f - a‖ ≤ ε := by
  refine k.line.eventually_near ((subset_field _).trans (k.lined_le le)) ?_ (mem_lined_of_mem_field <| small ·) (Subset.trans (union_subset (lineBase_le B' (subset_union_left.trans gen))
    (range_subset_iff.2 fun φ => mem_lined_of_mem_field (gen (.inr ⟨φ, rfl⟩)))) (field_mono ?_))
  · rintro g _ (⟨a, m, rfl⟩ | ⟨q, rfl⟩); exacts [.inl ⟨_, copy g a m, map_smul ..⟩, .inr ⟨q, ((Line.rational X'.k X'.F ℚ).fixed ..).symm⟩]
  rintro _ (⟨a, m | ⟨φ, rfl⟩, rfl⟩ | m); exacts [.inl (.inl ⟨a, m, rfl⟩), .inr ⟨φ, rfl⟩, .inl (.inr m)]

end

variable {P : Type} [FormsAsCovers.Graph.Meets d P] {W : Counted P} {H : W.Fibres 𝓖 Unit} {V : Submodule ℚ W.E} (h : ExponentAvoidance H V) (C : H.base.Small)

variable (H) in
abbrev onBase := (emb (Op W.Ω) W.F).comp (ofFEmb H.hom.emb)

namespace ExponentAvoidance

def rooms : Submodule ℚ H.base.E := (lower H C).comap (h.proj.comp H.hom.exp).toRatLinearMap

instance : Countable C.V := have := C.chart.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)

instance [Countable V] : Countable (h.rooms C) :=
  have : Countable (lower H C) := (H.hom.exp.toRatLinearMap.submoduleMap_surjective C.V).countable
  Function.Injective.countable (f := fun ψ : h.rooms C => ((⟨_, ψ.2⟩ : lower H C), (⟨_, h.rest (H.hom.exp ψ)⟩ : V))) fun a b e => Subtype.ext <| H.hom.injective <| by
    simpa using congr(($e).2.1 + h.exp ($e).1.1)

abbrev covered : Set W.F := range (onBase H) ∪ range fun ψ : h.rooms C => W.x (H.hom.exp ψ)

variable {C}

theorem x_mem {ψ} (m : h.proj ψ ∈ lower H C) : W.x ψ ∈ h.covered C := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (h.le (h.rest ψ)) (h.exp_mem (m.imp fun _ => And.right))
  obtain rfl : H.hom.exp (a + b) = ψ := by rw [map_add, x, y, sub_add_cancel]
  exact .inr ⟨⟨_, m⟩, rfl⟩

theorem copy_mem (g : Laurent.Sym) : ∀ a ∈ h.covered C, g • a ∈ h.covered C := by
  rintro _ (⟨a, rfl⟩ | ⟨ψ, rfl⟩); exacts [.inl ⟨g • a, map_smul ..⟩, .inr ⟨ψ, (W.scalars.scalar ..).symm⟩]

variable (C) in
set_option maxHeartbeats 1600000 in
theorem eventually_core (A₀ : W.Atlas) : ∀ᶠ A in W.aligned, ∃ (good' : IsGood P H C A) (f : A₀.model.Hom A.model (· ∘ id)), f.change = h.hom.change ∧
    ∀ᶠ A₁ in W.models, ∃ (good : IsGood P H C A₁) (k : Core (good.fibred A₁.places someSplit) (good'.fibred A.places someSplit) () id (Halves.rest A.places (H.index ()))),
      k.change = h.hom.change ∧ letI Λ := range (@emb k.line.Λ A.model.line.F _ _ k.line.consts)
      ↑(lined A.model (h.covered C)) ⊆ Λ ∧ ∀ {D} {ε : ℝ}, IsConvex D → 0 ≤ D → 0 < ε → ∀ᶠ f in nearIn Λ D, ∃ a ∈ lined A.model (h.covered C), ‖f - a‖ ≤ ε := by
  filter_upwards [A₀.eventually_maps h.hom, aligned_le (eventually_isGood P H C), aligned_le (h.beside.eventually_wide P C)] with A maps good' core
  let f : A₀.model.Hom A.model (· ∘ id) := Atlas.hom maps ⟨(.inl ⟨·, fun _ => rfl⟩), id⟩ (fun ψ => funext (h.val · ψ)) ⟨1, one_pos, fun _ => (one_mul _).ge⟩
  refine ⟨good', f, rfl, ?_⟩
  filter_upwards [core A₀, eventually_isGood P H C, eventually_countable_forall.2 fun ψ : C.V => W.eventually_mem (h.proj (H.hom.exp ψ)),
    eventually_countable_forall.2 fun φ => W.eventually_mem (h.proj ((someSplit : Split H C A).σ φ))] with A₁ core good one two
  generalize (someSplit : Split H C A₁) = S
  obtain ⟨k, e, sub⟩ := core good S C good' someSplit A.places id f rfl h.val ⟨1, one_pos, (⟨·, rfl, (one_mul _).ge⟩)⟩ ⟨_, Divisors.majorant_mem, 0, zero_mem _, (add_zero _).ge⟩
  have le : h.covered C ⊆ range (@emb k.Λ W.F _ _ k.consts) := by
    rintro _ (⟨a, rfl⟩ | ⟨ψ, rfl⟩) <;> refine sub (.inl ?_)
    exacts [.inl ⟨_, H.le ((range_graph_iff _).2 ⟨a, rfl⟩), rfl⟩, .inr ⟨_, S.zero _ ψ.2, rfl⟩]
  have key {ψ} (m : ∀ᶠ m in atTop, h.proj ψ ∈ (A₁.piece m).V) : W.x ψ ∈ field (h.covered C ∪ range fun φ => k.change.hom (W.x (S.σ φ))) := by
    obtain ⟨m, i⟩ := m.exists
    rw [← sub_add_cancel ψ (h.exp (S.σ (S.π (h.proj ψ)))), AddChar.map_add_eq_mul, e]
    exact mul_mem (subset_field _ (.inl (h.x_mem (by rw [map_sub, h.left]; exact S.sub m _ i)))) (subset_field _ (.inr ⟨_, h.hom.change_x _⟩))
  refine ⟨good, k, e, k.lined_le le, k.near_line le h.copy_mem (fun a => map_mem_field k.change.hom ?_
    (C.range_le H.hom (s := range (onBase H) ∪ range fun ψ : C.V => W.x (H.hom.exp ψ)) (.inl ⟨·, rfl⟩) (.inr ⟨·, rfl⟩) ⟨a, rfl⟩))
    (union_subset ((C.range_le H.hom (fun a => subset_field _ (.inl (.inl ⟨a, rfl⟩))) (key <| one ·)).trans (field_le (isSub_field _) subset_rfl)) (range_subset_iff.2 (key <| two ·)))⟩
  rw [e]
  rintro _ (⟨a, rfl⟩ | ⟨ψ, rfl⟩) <;> apply subset_field
  exacts [.inl ⟨a, (h.hom_emb _).symm⟩, mem_of_eq_of_mem (h.hom.change_x _) (h.x_mem ⟨ψ, ψ.2, (h.left _).symm⟩)]

end ExponentAvoidance
end FormsAsCovers.Summit.Far.Halves
