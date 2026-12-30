import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TermQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.FixedFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TermRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.FixingAllFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Yoneda Powers Summit.Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume
variable {P P₀ : Type} [Divisors P] [FormsAsCovers.Graph.Meets 1 P₀] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas}
  {pull : (P₀ → ℝ) → P → ℝ} {𝔽 : CoverField L} {𝓣 : 𝔽.Two} (holds : W.Holds 𝓣) (f : A.model.Lower X pull)

def bare : ConstantCompositum ((Change.ofOnto (marked holds).consts (marked holds).hom (marked holds).hom_const (marked holds).onto).trans f.change) := Classical.arbitrary _

abbrev bareRing : Subring X.F := (bare holds f).ι.toRingHom.range

abbrev bareHom : (bare holds f).F →ₒ X.self.Fn := (X.self.embed.comp X.self.change.hom).comp (bare holds f).ι

theorem bare_spec : Diagonal.True.IsSub (bareRing holds f) ∧ (∀ c, emb X.k X.F c ∈ bareRing holds f) ∧ (∀ g : 𝔖, ∀ x ∈ bareRing holds f, g • x ∈ bareRing holds f) ∧
    (∀ x, f.change.hom ((marked holds).hom x) ∈ bareRing holds f) ∧ ∀ x ∈ bareRing holds f, Summit.Transport.ground X.self x ∈ (bareHom holds f).toRingHom.range :=
  ⟨Diagonal.True.isSub_range _, (⟨_, (bare holds f).const ·⟩), fun g _ ⟨x, e⟩ => ⟨g • x, e ▸ _root_.map_smul (bare holds f).ι g x⟩, (⟨_, (bare holds f).same ·⟩), fun _ ⟨x, e⟩ => ⟨x, e ▸ rfl⟩⟩

variable (A) in
def AbsorbsExponent (ψ : W.E) : Prop := (∀ᶠ n in atTop, ψ ∈ (A.piece n).V) ∧ ∃ u : ℕ → Op 𝔽.Sq, (∀ i, IsUnit (u i)) ∧ ∀ n, ψ ∈ (A.piece n).V → ∀ Y : A.model.Over,
  Tendsto (fun i => Y.embed (Y.change.hom ((marked holds).hom (u i)))) late (Y.nearby (W.val · ψ))

theorem eventually_stocked (onto : Function.Surjective (ofFEmb holds.emb)) (ψ) : ∀ᶠ A in W.models, AbsorbsExponent A holds ψ := by
  obtain ⟨a, m⟩ := W.monos.exists_mono ψ
  obtain ⟨u, rfl⟩ := onto.comp_left a
  exact (W.eventually_mem ψ).and ((eventually_matrices m).mono fun _ k => ⟨u, fun i => isUnit_iff_rank.2 (((ofFEmb holds.emb).rank_map _).symm.trans
    (isUnit_iff_rank.1 (Pi.isUnit_iff.1 (isUnit_iff_exists.2 ((W.monos.inv m).imp fun _ => And.right)) i))), k⟩)

variable (A) in
abbrev within (E : Submodule ℚ W.E) (n : ℕ) : Submodule ℚ (A.model.E n) := E.comap (A.piece n).V.subtype

variable {E : Submodule ℚ W.E}

theorem hasMatrices_bare (stock : ∀ ψ ∈ E, AbsorbsExponent A holds ψ) : Robustness.Link.Wide.HasMatrices (Y := f.under X.self) (within A E) (bareHom holds f).toRingHom.range :=
  .of (Y := f.under X.self) (bareHom holds f) fun n φ m => let ⟨_, u, unit, lim⟩ := stock _ m
    ⟨((bare holds f).hom <| u ·), fun i => (unit i).map _, (lim n φ.2 (f.under X.self)).congr fun _ => congrArg (X.self.embed.comp X.self.change.hom) ((bare holds f).same _).symm⟩

variable [IsCover 𝔽]

section
variable {K : Type} [OpField K] {i : Op (Far.Const L) →ₒ K} (home : ClosureSquareData i) (k : X.k → Op home.Ω)

def IsValue (v : (bare holds f).F →+* Op home.Ω) : Prop := (∀ a, v (emb _ _ a) = k a) ∧ (∀ x, v ((bare holds f).hom x) = ofFEmb ((home.σ.comp (toClosure 𝔽)).comp 𝔽.swap) x) ∧
  ∀ ⦃U x⦄, Lies U x → Lies U (v x)

open Classical in
def value : (bare holds f).F → Op home.Ω := if h : ∃ v, IsValue holds f home k v then h.choose else 0

variable {holds f home k}

theorem IsValue.eq {v} (h : IsValue holds f home k v) : value holds f home k = v := by
  have e : ∃ v, IsValue holds f home k v := ⟨v, h⟩
  have cont (φ : (bare holds f).F →+* Op home.Ω) := (AddMonoidHomClass.isometry_of_norm φ (rank_hom φ)).continuous
  rw [value, dite_eq_left e]
  exact funext <| mem_of_generates (bare holds f).generates (A := e.choose.eqLocus v) (fun a => (e.choose_spec.1 a).trans (h.1 a).symm)
    (fun x g => _root_.map_smul (bare holds f).hom g x ▸ (e.choose_spec.2.1 _).trans (h.2.1 _).symm)
    (fun u (m : e.choose u = v u) => left_inv_eq_right_inv (a := v u) (by rw [← m, ← map_mul]; simp) (by rw [← map_mul]; simp)) (isClosed_eq (cont _) (cont v))

theorem lies_value (site : Site ↪ Site) (T : Set Site) : ∀ y ∈ (bareHom holds f).toRingHom.range, Lies (site ⁻¹' T)ᶜ y →
    ∃ x, bareHom holds f x = y ∧ Lies Tᶜ (QuaternionForms.move site (value holds f home k x)) := by
  rintro _ ⟨x, rfl⟩ l
  refine ⟨x, rfl, (lies_move site ?_).mono (Set.image_preimage_subset site Tᶜ)⟩
  rw [value]; split_ifs with h
  exacts [h.choose_spec.2.2 ((bareHom holds f).lies_iff.1 l), .of_fixed smul_zero]
end

namespace Floor
variable {f} {i : Op (Far.Const L) →ₒ Y.flat.C} {home : ClosureSquareData i} (Φ : Floor (Y := Y.flat) H f home 𝔽) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] (ζ : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

structure Undoes : Prop where
  fixes (s) : Yoneda.Fixes Φ.B s
  flow : ∃ ρ, Φ.flowed.Scales holds ρ ∧ (Φ.guest.s, Φ.guest.t) = (.log (ρ 0), .log (ρ 1))

variable {Φ holds} (h : Φ.Undoes holds)
include h

theorem Undoes.exists_back : ∃ b : Op 𝔽.Sq →ₒ Op 𝔽.Sq, ∀ x, Φ.flowed.hom (b x) = (marked holds).hom x ∧
    Φ.guest.ψ (Bunch.incl (Φ.U.hom (b x))) = ofFEmb ((home.σ.comp (toClosure 𝔽)).comp 𝔽.swap) x := by
  obtain ⟨ρ, scales, e⟩ := h.flow
  refine ⟨ofFEmb (𝔽.flows (-.log (ρ 0)) (-.log (ρ 1))), fun x => ⟨(scales.hom _).trans (congrArg holds.hom (Op.graph_inj.1 (by simp))), (Φ.guest.same _).trans ?_⟩⟩
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]; exact Op.graph_inj.1 (by simp)

theorem Undoes.exists_hom : ∃ m : (bare holds f).F → Φ.U.F, ∀ x, Φ.U.ι (m x) = Y.flat.embed (Y.flat.change.hom ((bare holds f).ι x)) ∧
    value holds f home (fun a => emb (Bunch Y.flat.C) _ (Bunch.incl (UltraPower.diag late (UltraPower.diag late (Y.flat.change.j a))))) x = Φ.guest.ψ (Bunch.incl (m x)) := by
  obtain ⟨b, back⟩ := h.exists_back
  let c := (Y.flat.change.trans (.ultra _ _ late)).trans (.ultra _ _ late)
  let e := c.hom.comp (bare holds f).ι
  have const (a) : Φ.U.ι (emb _ _ (c.j a)) = e (emb _ _ a) := (Φ.U.const _).trans ((congrArg c.hom ((bare holds f).const a)).trans (c.const a)).symm
  have square (x) : Φ.U.ι (Φ.U.hom (b x)) = e ((bare holds f).hom x) := (Φ.U.same _).trans (congrArg c.hom ((congrArg f.change.hom (back x).1).trans ((bare holds f).same x).symm))
  have sub := Diagonal.True.isSub_range Φ.U.ι.toRingHom
  choose m spec using show ∀ x, ∃ y, Φ.U.ι y = e x from mem_of_generates (bare holds f).generates (A := Φ.U.ι.toRingHom.range.comap e.toRingHom) (⟨_, const ·⟩)
    (fun x g => _root_.map_smul (bare holds f).hom g x ▸ ⟨_, square _⟩) (fun u => sub.inv (u := u.map e.toMonoidHom))
    (sub.closed.preimage (AddMonoidHomClass.isometry_of_norm _ e.rank_map).continuous)
  have inj : Function.Injective Φ.U.ι := Φ.U.ι.injective
  let φ : (bare holds f).F →+* Φ.U.F := .mk' ⟨⟨m, inj (by simp only [spec, map_one])⟩, fun _ _ => inj (by simp only [spec, map_mul])⟩ fun _ _ =>
    inj (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, spec, map_add])
  exact ⟨m, fun x => ⟨spec x, congrFun (IsValue.eq (v := (Φ.guest.ψ.comp Bunch.incl).toRingHom.comp φ)
    ⟨fun a => (congrArg Φ.guest.ψ ((congrArg Bunch.incl (inj ((spec _).trans (const a).symm))).trans ((Bunch.change (K := Y.flat.C) (F := Φ.U.F)).const _))).trans (Φ.guest.const _),
      fun x => (congrArg (Φ.guest.ψ <| Bunch.incl ·) (inj ((spec _).trans (square x).symm))).trans (back x).2,
      fun _ x l => (Φ.guest.ψ.comp Bunch.incl).lies_iff.2 (Φ.U.ι.lies_iff.1 ((congrArg _ (spec x)).mpr (e.lies_iff.2 l)))⟩) x⟩⟩

include ζ count apart inf in
theorem Undoes.isMonomial (stock : ∀ ψ ∈ E, AbsorbsExponent A holds ψ) {K : (convex P₀).Convex} (big : A.model.IsBig K) (low : ∀ v, poles Φ.flowed v ∈ Deg K) :
    ∀ k, ∀ φ ∈ Robustness.Along.exps f (within A E) k, ∃ x, Φ.baseComparison₃.IsMonomial φ x := by
  rintro k _ ⟨φ, mem, rfl⟩
  obtain ⟨⟨b, back⟩, -, u, unit, lim⟩ := And.intro h.exists_back (stock _ mem)
  obtain ⟨D, g, a, tidy⟩ := exists_tidy (Free.sheaf (f.under Y) (inv_pos.2 Φ.base.big) K)
  obtain ⟨_, γ, c, -⟩ := exists_tidy (Free.sheaf (f.under Y) one_pos K)
  obtain ⟨flat⟩ : Nonempty (Model.Over.Flat fun _ => D.M) := Model.Over.nonempty_flat big (fun a => (ENNReal.exists_nat_gt (D.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  have pencils := Φ.base.lowPencils Φ.U Φ.Λ low
  obtain ⟨line, even⟩ := pencils.isLine (E := D) flat big Φ.base.big tidy ((Yoneda.hasSectionRanks_sheaf _ _ K).of_iso g a.iso) fun p => by
    rw [pencils.vol_eq rfl ((Yoneda.hasSectionRanks_sheaf _ one_pos K).of_iso γ c.iso) p, mul_comm]; exact mul_inv_cancel_right₀ Φ.base.big.ne' _
  obtain ⟨R⟩ := line.nonempty_trivial (Φ.sites ζ count apart inf).order
  obtain ⟨_, -, mono⟩ := Φ.base.areMatrices Φ.U Φ.Λ low Φ.dom (Φ.base.lowMatrices Φ.U Φ.Λ low R even (u := (b <| u ·))
    ⟨fun i => (unit i).map b, fun _ => h.fixes _, by simpa only [(back _).1]⟩ φ.2) (.of_forall fun _ => trivial)
  exact ⟨_, mono⟩

variable {ζ count apart inf} in
theorem Undoes.obeys [NeZero d] {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {ω o g n j} {V : Piece (Φ.sites ζ count apart inf) Z ω o g n} (Λ : RegularPieceModule V j) :
    Robustness.Along.Obeys (Λ.inner.under (.root Y.flat)) (bareHom holds f) (fun x => QuaternionForms.move (spectators (home.ground ζ count apart)).1
      (value holds f home (fun a => emb (Bunch Y.flat.C) _ (Bunch.incl (UltraPower.diag late (UltraPower.diag late (Y.flat.change.j a))))) x)) ⊤ := by
  obtain ⟨m, spec⟩ := h.exists_hom
  have fixed : ∀ x, x ∈ Φ.Λ.exchange.fixedElements Φ.baseComparison₃.reserved := mem_of_generates Φ.U.generates (Exchange.const_mem_fixedElements Set.subset_union_left)
    (fun x g => _root_.map_smul Φ.U.hom g x ▸ h.fixes _ Φ.U.change Φ.Λ Set.subset_union_left) (fun _ => Exchange.inv_mem_fixedElements Set.subset_union_left) Exchange.isClosed_fixedElements
  have all := Host.obeys _ _ Λ.R (fun _ => NearSectionPair.isSlender Λ.bed.tidy Λ.bed.big Λ.bed.pencils Λ.bed.base Λ.bed.flat) Λ.E.plain Λ.bed.big
  simp only [(spec _).2, ← (Φ.base.placing Φ.U Φ.Λ Φ.dom (C := home.ground ζ count apart) inf).site_eq]
  exact all.under (.root Y.flat) (i := m) (tendsto_principal.2 (.of_forall fun _ => fixed _)) fun x =>
    (spec x).1.trans ((UltraPower.map_mk (UltraPower.map late Y.flat.change.hom) fun _ : ℕ => UltraPower.diag late ((bare holds f).ι x)).trans
      (congrArg (UltraPower.diag late) (UltraPower.map_mk Y.flat.change.hom fun _ : ℕ => (bare holds f).ι x))).symm
end Floor

end FormsAsCovers.Summit.Prime.Term
