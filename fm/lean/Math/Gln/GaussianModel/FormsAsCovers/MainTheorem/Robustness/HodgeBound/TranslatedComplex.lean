import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.NearIdentityFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology NumberField Fibres Robustness

open GaussianFoundations.Laurent Grand.Variety in
def Model.Hom.Extends.toPower {P P' K F F' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {π} {f : X.Hom X' π} [OpField K] [OpField F]
    [OpField F'] [Consts K F] [Consts K F'] {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : f.Extends c c') :
    f.Extends (c.trans (.ultra _ _ late)) (c'.trans (.ultra _ _ late)) :=
  ⟨UltraPower.map late e.hom, (UltraPower.mk_surjective late).forall.2 fun a => by simp only [emb_mk, UltraPower.map_mk, e.const],
    fun s => (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => e.comm s))⟩

namespace Counted.Atlas
variable {P : Type} {d : ℕ} [Meets d P] {W : Counted P} (A : W.Atlas) {φ : ℕ → ℕ} (h : StrictMono φ)

def reindexAtlas : W.Atlas where
  piece := A.piece ∘ φ
  mono := A.mono.comp h.monotone
  base l := A.base (h.monotone l)
  dense ψ ε z := (A.dense ψ ε z).imp fun n => .imp fun _ => .imp_left (A.mono (h.id_le n) ·)

def toSubsequenceAtlas : A.model.Hom (A.reindexAtlas h).model (· ∘ id) where
  isPull := ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩
  change := .id ..
  exp n := (Submodule.inclusion (A.mono (h.id_le n))).toAddMonoidHom
  maps n := ⟨fun _ => (Source.Piece.x ..).trans (Eq.symm (Source.Piece.x ..)), (A.base (h.id_le n)).congr fun _ => (Set.image_id _).symm⟩
  val _ _ := rfl
  weak := ⟨1, one_pos, by simp⟩

end Counted.Atlas

theorem Robustness.exists_stable {P ι : Type} [Divisors P] [Countable ι] {ρ : ι → P → P} (pulls : ∀ i, Exact.Pulls (ρ i)) {B : P → ℝ} (c : IsConvex B) :
    ∃ H, IsConvex H ∧ IsConvex (H - B) ∧ ∀ i, ∃ r > (0 : ℝ), IsConvex (H - r • H ∘ ρ i) := by
  choose C pos le using fun i => (pulls i Divisors.majorant_mem).isDivisor.exists_le
  obtain ⟨⟨M, _, size⟩, ε, z, s, sum, lt⟩ := And.intro c.isDivisor.exists_le (NNReal.exists_pos_sum_of_countable one_ne_zero ι)
  replace sum := NNReal.hasSum_coe.2 sum
  have r0 (i) : 0 < ε i / C i := div_pos (z i) (pos i)
  let U (k : ℕ) := (fun (u : P → ℝ) p => ∑' i, ε i / C i * u (ρ i p))^[k] B
  have step (k p) : U (k + 1) p = ∑' i, ε i / C i * U k (ρ i p) := congrFun (Function.iterate_succ_apply' ..) p
  have term {k} (h : SizeLE (U k) (M * s ^ k)) (i) : SizeLE (fun p => ε i / C i * U k (ρ i p)) (ε i * (M * s ^ k)) := fun p => by
    have := pos i
    grw [norm_mul, Real.norm_of_nonneg (r0 i).le, h (ρ i p), show majorant (ρ i p) ≤ _ from le_of_abs_le (le i p)]; exact le_of_eq (by field_simp)
  have all (k) : IsConvex (U k) ∧ SizeLE (U k) (M * s ^ k) := by
    induction k with
    | zero => exact ⟨c, by rwa [pow_zero, mul_one]⟩
    | succ k ih => exact ⟨(IsConvex.tsum (fun i => (pulls i ih.1).const_mul (r0 i).le) (term ih.2) (sum.summable.mul_right _)).congr fun p => (step k p).symm, fun p =>
      step k p ▸ (tsum_of_norm_bounded ((sum.mul_right _).mul_right _) (term ih.2 · p)).trans_eq (by ring)⟩
  have geo := (summable_geometric_of_lt_one s.coe_nonneg lt).mul_left M
  have each (p) : Summable (U · p) := .of_norm_bounded (geo.mul_right _) (all · |>.2 p)
  refine ⟨_, .tsum (all · |>.1) (all · |>.2) geo, (IsConvex.tsum (fun k => (all (k + 1)).1) (fun k => (all (k + 1)).2) ((summable_nat_add_iff 1).2 geo)).congr
    fun p => eq_sub_of_add_eq' (each p).tsum_eq_zero_add.symm, fun i => ⟨_, r0 i, ?_⟩⟩
  have rest (k) : IsConvex fun p => U (k + 1) p - ε i / C i * U k (ρ i p) :=
    (IsConvex.tsum (T := {j // j ∉ ({i} : Finset ι)}) (fun j => (pulls j (all k).1).const_mul (r0 j).le) (term (all k).2 ·) ((sum.summable.mul_right _).subtype _)).congr fun p => by
      rw [step, ← (Summable.of_norm_bounded ((sum.summable.mul_right _).mul_right _) (term (all k).2 · p)).sum_add_tsum_subtype_compl {i}]; simp
  refine (c.add (IsConvex.tsum rest (M := fun k => M * s ^ (k + 1) + ε i * (M * s ^ k))
    (fun k p => (norm_sub_le_of_le ((all _).2 p) (term (all k).2 i p)).trans (add_mul ..).ge) (((summable_nat_add_iff 1).2 geo).add (geo.mul_left _)))).congr fun p => ?_
  rw [((summable_nat_add_iff 1).2 (each p)).tsum_sub ((each _).mul_left _), tsum_mul_left, ← add_sub_assoc]
  exact congrArg (· - _) (each p).tsum_eq_zero_add.symm

namespace Total
open GaussianFoundations (Lin World)
open FormsAsCovers.Cover.Model FormsAsCovers.Tests.Global

variable {L : Lin} [World L] [Arith L] {n N : ℕ} [HasField n] [NeZero n] [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) {A B : T.counted.Atlas} {g : Special n}

def moveHom (h : ∀ k, (T.symmetry g).Maps (A.piece k) (B.piece k)) : A.model.Hom B.model (· ∘ (g⁻¹ • ·)) :=
  Counted.Atlas.hom h ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, T.moves.convex _⟩ (fun ψ => funext fun p => by simpa only [smul_inv_smul] using! T.val_symmetry g (g⁻¹ • p) ψ)
    ((T.moves.bound g⁻¹).imp fun _ => .imp_right fun l p => (l p).2)

def moveSelf (h : ∀ k, (T.symmetry g).Maps (A.piece k) (B.piece k)) : (T.moveHom h).Extends A.model.self.change B.model.self.change :=
  ⟨(T.symmetry g).change.hom, fun a => (T.source.scalars.adjoins.tower a).subst (motive := fun x => (T.symmetry g).change.hom x = x) <| ((T.symmetry g).change_emb _).trans
    (congrArg _ (GaussianFoundations.Laurent.Op.graph_inj.1 ((GaussianFoundations.Laurent.graph_ofFEmb ..).trans (T.acts.const g ((Grand.Volume.const_iff T.source.k).2 ⟨a, rfl⟩))))), fun _ => rfl⟩

theorem eventually_exists_strictMono_maps (g) : ∀ᶠ A in T.counted.models, ∃ φ, ∃ h : StrictMono φ, ∀ k, (T.symmetry g).Maps (A.piece k) ((A.reindexAtlas h).piece k) :=
  (Counted.eventually_symmetric (W := T.counted) (T.symmetry g)).mono fun _ h => let ⟨φ, a, b⟩ := extraction_forall_of_eventually h; ⟨φ, a, b⟩

theorem exists_matches (G : Subgroup (Special n)) [Countable G] {U : T.P → ℝ} (c : IsConvex U) : ∃ H₀ : (convex T.P).Convex, IsConvex (H₀.1 - U) ∧
    ∀ H H', Deg H = Deg H₀ → Deg H' = Deg H₀ → ∀ g ∈ G, SameDegrees H H' (g • ·) := by
  obtain ⟨H₀, c, le, stable⟩ := exists_stable (ρ := fun (g : G) (p : T.P) => g.1 • p) (fun _ _ => T.moves.convex _) c
  have keeps {g} (m : g ∈ G) {u} : u ∈ Deg ⟨H₀, c⟩ → u ∘ (g • ·) ∈ Deg ⟨H₀, c⟩ := by
    obtain ⟨r, z, l⟩ := stable ⟨g, m⟩
    exact IsPull.mem_deg (pull := (· ∘ (g • ·))) ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, T.moves.convex _⟩
      ⟨r⁻¹, (c.const_mul (inv_pos.2 z).le).add (T.moves.convex g c), (l.const_mul (inv_pos.2 z).le).congr fun _ => by dsimp; field_simp⟩
  refine ⟨⟨H₀, c⟩, le, fun H H' e e' g m => ⟨e'.ge (keeps m (e.le ((convex _).polar H).2)), ?_⟩⟩
  obtain ⟨r, -, l⟩ := e.ge (keeps (inv_mem m) (e'.le ((convex _).polar H').2))
  exact ⟨(|r| + 1)⁻¹, by positivity, (T.moves.convex g ((IsConvex.add l (IsConvex.const_mul H.2 (c := |r| + 1 - r) (by grind))).const_mul
    (c := (|r| + 1)⁻¹) (by positivity))).congr fun p => by simp [Tests.Space.polar]; field_simp; ring⟩

abbrev pairAt (p : T.P) : Pair n := (T.place p).1

theorem isFamily_pairAt : Infinity.True.IsFamily T.pairAt := ⟨T.places.chains, T.places.dets, T.good⟩

theorem pairAt_smul (g : Special n) (p) : T.pairAt (g • p) = shift g (T.pairAt p) := congrArg Prod.fst (T.moves.eq g p)

theorem det_smul (g : Special n) (p) : (T.pairAt (g • p)).det = (T.pairAt p).det := by rw [pairAt_smul]; exact one_smul ..

theorem special_smul (g : Special n) (𝔭) : special T.pairAt 𝔭 ∘ (g • ·) = special T.pairAt 𝔭 := by
  ext; simp only [Fibres.special, Function.comp, Pi.inf_apply, Fibres.leg, Fibres.leg', det_smul]

theorem isSpecial_smul (g : Special n) {𝔭 : GaussianFoundations.Ideles.Place (Fld n)} (good : ↑N ∉ 𝔭.asIdeal) : IsSpecial (special T.pairAt 𝔭 ∘ (g • ·)) N (T.pairAt ∘ (g • ·)) := by
  have U := FormsAsCovers.Tests.Flat.IsUnits.smul ⟨T.places.chains.2, T.places.chains.3⟩ (resGL n g.toGL)
  simp only [← shift_chain, ← pairAt_smul] at U
  exact isSpecial (pr := T.pairAt ∘ (g • ·)) ⟨⟨fun _ => Pair.fixed _, U.1, U.2⟩, by simpa only [Function.comp, det_smul] using T.places.dets,
    T.good.imp fun _ => .imp_right fun h _ => h _⟩ T.rank good

variable (N) in
theorem exists_near_translate (d : ℕ) [NeZero d] : ∃ (U : T.P → ℝ) (q : ℕ), IsConvex U ∧ ∀ {w : Lattices n N → ℝ} {σ}, IsRapid w σ → ∀ ε > 0, ∀ᶠ m in 𝓝 1,
    ∀ g : Special n, resGL n g.toGL = m → ∀ 𝔭 : GaussianFoundations.Ideles.Place (Fld n), ↑N ∉ 𝔭.asIdeal → ∀ᶠ H in polars T.P, ∀ {X : Summit.Model T.P d} (Y : X.Over),
      ∀ (V : Type) [Ring V] [Algebra ℚ V] [RamanujanBound.BigLength V],
      ∀ R ≥ (1 : ℝ), IsConvex (R • H.1 - U) → Robustness.IsBounded (Y := Y) (H := H) (V := V) (special T.pairAt 𝔭) (ε * R ^ q)
        (Robustness.finite (T.pairAt ∘ (g⁻¹ • ·)) w (special T.pairAt 𝔭) - Robustness.finite T.pairAt w (special T.pairAt 𝔭)) := by
  obtain ⟨U, c, k⟩ := Fibres.exists_continuous (N := N) T.isFamily_pairAt T.rank
  obtain ⟨q, k⟩ := k d
  refine ⟨U, q, c, fun v ε z => ((continuous_inv.tendsto' 1 1 inv_one).eventually (eventually_slight (k v ε z))).mono ?_⟩
  rintro _ near g rfl 𝔭 good
  obtain ⟨x, k, e⟩ := near (inv_mem (restrictScalarsGL_mem ..))
  have zero : Tube.position (Frame.toGL x.1) = 0 := by rw [e, Tube.position, ← map_inv, ← map_inv, absDet_special]; simp
  replace k := k ((position_toGL _).symm.trans zero) (ρ := id) (fun _ => id) (isSpecial T.isFamily_pairAt T.rank good) (T.special_smul g⁻¹ 𝔭 ▸ T.isSpecial_smul g⁻¹ good)
    ⟨fun p => by simp only [Function.comp, pairAt_smul, shift_chain, e, map_inv, id, inv_smul_smul], fun p s => by simp only [Function.comp, det_smul, zero, zero_add, id]⟩
  filter_upwards [polars_values k, polars_mem (Submodule.subset_span c)] with H k m X Y V _ _ _ R one dom
  exact isBounded_of ((k Y V R one ⟨⟨_, sub_mem (R • (convex _).polar H).2 m⟩, dom, rfl⟩ (Robustness.isTest_euler ..)).of_le (mul_one _).le)

end Total
end FormsAsCovers.Summit
