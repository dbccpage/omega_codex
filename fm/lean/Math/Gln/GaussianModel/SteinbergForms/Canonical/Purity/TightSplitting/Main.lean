import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.CornerLifts
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.Flow

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Folding.Flats SteinbergForms.Crossing SteinbergForms.Crossing.Fibres
open SteinbergRankThree (Bop)

theorem Map.Tame.corners {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} [SteinbergRankThree.Datum] {n : ℕ}
    [n.AtLeastTwo] {I : Type} [Countable I] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Filling.Fibre n (K i)}
    {C : ∀ i, Map.StretchedReading₂ v (Y i)} {M Φ T Z} {ε : ℝ} (h : Map.Tame 𝒰 C M Φ) (mT : T ∈ v.frames) (big : 1 ≤ T.width) (mZ : v.field Z) (compl : Disjoint T.space Z) (p : ε ∈ Set.Ioo 0 1) :
    ∀ᶠ ψ in G.thin, ∃ a, ∃ θ > 0, ∀ᶠ i in 𝒰, ∀ δ > 0, ∃ c, Corners (Y i) ((C i).point · (T.K v.pt ψ ⊔ Z)) a ((1 - ε) • Φ T.width) δ c ∧
      (1 - ε) * (T.unit * ψ.area) * (θ * M i) ≤ (Y i).gauss.mean fun y => PairedFactors.dep (θ * M i) (c 0 y).lattice (sub ((C i).point y (T.K v.pt ψ ⊔ Z))) := by
  obtain ⟨X⟩ : Nonempty (Map.Setup v) := inferInstance
  obtain ⟨g, -, off⟩ := exists_perm_disjoint Set.countable_empty T.countable ((Set.countable_iUnion (Y · |>.countable)).union X.countable) (by simp)
  refine (h.exists_corners X (Z := perm g Z) (v.move_mem mT g) big off (by simpa) (by simpa [disjoint_iff] using congr(perm g $compl.eq_bot)) p).mono fun ψ ⟨a, θ, q, k⟩ =>
    ⟨a, θ, q, k.mono fun i k δ q => ?_⟩
  obtain ⟨c, ⟨int, agree⟩, long⟩ := k δ q
  have e (y) : (C i).point y ((T.move g).K v.pt ψ ⊔ perm g Z) = perm g ((C i).point y (T.K v.pt ψ ⊔ Z)) := by
    rw [← (C i).point y |>.map_perm g (Class.sup _ (v.field_K mT ψ) mZ), GaussianFoundations.Hom.map_sup]; rfl
  obtain ⟨c, rfl⟩ := MulAction.surjective g c
  simp only [e, Pi.smul_apply] at agree long
  refine ⟨c, ⟨fun J => by simpa using (int J).perm g⁻¹, fun J => le_of_eq_of_le (congrArg _ (funext fun y => ?_)) (agree J)⟩, long.trans_eq (congrArg _ (funext fun y => ?_))⟩
  · rw [← smul_sub, ← (perm g).excess_hom_eq, Bop.val_perm]; congr 1; simp [-map_sub]
  rw [PairedFactors.dep, PairedFactors.dep, ← len_move g ((c 0 y).lattice ⊓ _)]; simp [-len_move, Bop.lattice_perm]

def Folding.scales : Filter ℝ := .map (fun k : ℕ => -(k : ℝ)) (hyperfilter ℕ)

instance : Folding.scales.NeBot := map_neBot

theorem Folding.scales_le : Folding.scales ≤ atBot := (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [IsRich E'] [IsRich Fn] [𝓜.S.Generating] [𝓜.S.Smooth] [SteinbergRankThree.Datum] {A : Approach X 𝒱} (L : A.Limit) (s : Φ)

namespace Approach.Limit

abbrev reading (j : ℕ × L.I) := ((L.coverings (s * 𝓕.Fr fun _ => -j.1)).map j.2).stretch (Real.exp_pos (-j.1))

theorem eventually_scale (r) : ∀ᶠ i in L.𝒰, 1 ⊔ Real.exp r * (L.c * A.M (L.π i)) = Real.exp r * (L.c * A.M (L.π i)) :=
  ((((A.big.comp L.tendsto).const_mul_atTop L.c_pos).const_mul_atTop (Real.exp_pos r)).eventually_ge_atTop 1).mono fun _ => sup_of_le_right

theorem tame : Map.Tame ((hyperfilter ℕ).bind fun k => L.𝒰.map (k, ·)) (L.reading s) (fun j => 1 ⊔ Real.exp (-j.1) * (L.c * A.M (L.π j.2))) (A.widths s) := by
  obtain ⟨⟨z, size⟩, ⟨f, cont, act⟩, mixes⟩ := L.steady s
  obtain ⟨i⟩ := L.𝒰.nonempty_of_mem univ_mem
  have same (r i g) : (A.mapping (s * 𝓕.Fr r) i).φ.act g = (A.mapping s i).φ.act g := by
    rw [A.act_mapping, A.act_mapping, ContinuousMulEquiv.symm_apply_eq]; simp [𝓕.aut_mul, 𝓕.aut_Fr]
  refine ⟨by have := SteinbergForms.Base.two_le_m; exact Nat.succ_le_succ this, fun _ => le_sup_left, fun j => .mk _ _ ?_, ⟨⟨z, size i ▸ ((L.coverings s).map i).T.size_pos, fun j =>
    ⟨_, ⟨Real.exp_pos (-j.1), by simp⟩, congrArg (Real.exp (-j.1) • ·) (size j.2)⟩⟩, ⟨f, cont, fun j b => (same ..).trans (act j.2 b)⟩, fun γ p => ?_⟩, fun x ε p => ?_⟩
  · refine Eq.subst (?_ : A.widths (s * 𝓕.Fr fun _ => -j.1) = _) ((L.coverings _).pulls j.2)
    exact ContinuousLinearMap.ext fun w => (congrArg A.width (funext fun k => by simp [𝓕.scale_mul, 𝓕.scale_Fr]; ring)).trans (map_smul A.width (Real.exp (-j.1)) ((𝓕.scaling s).scale * w))
  · obtain ⟨l, H, c, h⟩ := mixes γ p
    exact ⟨l, H, c, fun j => let ⟨g, a, b⟩ := h j.2; ⟨g, fun D => a (Real.exp (-j.1) • D), fun k => Set.mem_of_eq_of_mem (same ..) (b k)⟩⟩
  obtain ⟨t, -, h⟩ := L.tail_flow s x p
  exact ⟨t, eventually_bind.2 (.of_forall fun k => ((h (-k)).and (L.eventually_scale (-k))).mono fun i h => by have := h.1; rwa [mul_assoc, ← h.2] at this)⟩

theorem tight {N} (mem : N ∈ 𝓜.v.frames) (big : 1 ≤ N.width) : Tight 𝓜 L.𝒰 (L.coverings s).map (fun i => L.c * A.M (L.π i)) (A.widths s) N Folding.scales := fun Z c compl ε p => by
  have := L.countable
  refine ((L.tame s).corners mem big (𝓜.v.const_le c) compl.disjoint p).mono fun ψ ⟨a, θ, q, h⟩ => ⟨a, θ, q, eventually_map.2 <| (eventually_bind.1 h).mono fun k h δ q =>
    ((eventually_map.1 h).and (L.eventually_scale (-k))).mono fun i ⟨h, e⟩ => ?_⟩
  obtain ⟨c, ⟨int, agree⟩, long⟩ := h δ q
  have eq (y) (B : Fn.Sub Unit) : (L.reading s (k, i)).point y B = Map.point ((L.coverings s).map i) y (𝓕.act (𝓕.Fr fun _ => -k) B) := by
    have e (s) (B : Fn.Sub Unit) : Map.point ((L.coverings s).map i) y B = (A.fibre (L.π i)).map y (𝓕.act s B) := (Mapping.emb_onField ..).trans congr($(A.map_mapping ..) B)
    exact (e ..).trans (.trans (by rw [← Action.mul_apply, 𝓕.Fr_comm]) (e ..).symm)
  simp only [e] at long
  simp only [← eq]
  refine ⟨c, ⟨fun J => ?_, agree⟩, by rwa [mul_assoc θ]⟩
  convert ((L.sequence.Y i).gauss.integral_stretch (Real.exp_pos (-k))).1 (int J) using 1
  simp [smul_sub, Filling.Divisor.corner, mul_smul]

end Approach.Limit
end SteinbergForms.Canonical
