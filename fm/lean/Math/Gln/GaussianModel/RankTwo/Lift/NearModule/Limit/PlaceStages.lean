import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Place
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.IntermediateFields
import Gln.GaussianModel.RankTwo.Descent.Modules.ValuedFields
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.Points
import Gln.GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Descent Filter Topology ValuedField

variable {ι κ : Type} [Finite ι] [Finite κ]

section
variable {I : Type} {l : Filter I} {L L' : I → Lin} [∀ i, Sited (L i)] [∀ i, Sited (L' i)] {k : Lin} [Sited k] (V : Prelimit l L k) (W : Limit l L' k)

theorem rep_of_near {X : k.Sub ι} {x} (h : W.Near X x) : W.Rep X x := by
  obtain ⟨y, -, r⟩ := W.exists_rep X
  exact W.congr r (dist_self X ▸ W.closure.dist (W.near r) h)

def keeps (ρ : ∀ i, Galois.Point (L i) (L' i)) : Class k :=
  have key {ι : Type} [Finite ι] {X : k.Sub ι} {x y} (v : V.Rep X x) (w : W.Rep X y) (c : ∀ i, ρ i (x i) ≤ y i ∨ y i ≤ ρ i (x i)) :
      ∃ x, V.Rep X x ∧ W.Rep X fun i => ρ i (x i) := ⟨x, v, W.congr w <| squeeze_zero (fun _ => dist_nonneg) (g := fun i => |rk (y i) - rk (x i)|) (fun i => by
    rw [← (ρ i).rk_eq]
    obtain c | c := c i
    exacts [(dist_comm ..).trans_le ((dist_of_le c).trans_le (le_abs_self _)), (dist_of_le c).trans_le (abs_sub_comm (rk (y i)) _ ▸ le_abs_self _)])
    (by simpa using ((W.rk w).sub (V.rk v)).abs)⟩
  { Mem X := ∃ x, V.Rep X x ∧ W.Rep X fun i => ρ i (x i)
    top := key V.top W.top (by simp)
    inf := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => key (V.inf a c) (W.inf b d) fun _ => .inl (Lax.inf_le ..)
    map := fun ⟨_, a, b⟩ => key (V.map _ a) (W.map _ b) fun _ => .inr (Lax.map_le ..)
    comap := fun ⟨_, a, b⟩ => key (V.comap _ a) (W.comap _ b) fun _ => .inl (Lax.comap_le ..) }

theorem tendsto_mean_depths {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {P : I → Type} (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean] {d : Filter ℝ}
    [d.IsCountablyGenerated] {θ : I → ℝ} (u : ℝ × (Σ i, P i) → ℝ) (b : Bdd u) {U}
    (h : ∀ z : ∀ i, P i, Tendsto (fun j => u (j.1, ⟨j.2, z j.2⟩)) (depths 𝒰 d θ) (𝓝 (U z))) :
    Tendsto (fun j => w j.2 fun z => u (j.1, ⟨j.2, z⟩)) (depths 𝒰 d θ) (𝓝 (Weight.ulim 𝒰 w U)) := by
  obtain ⟨C, b⟩ := b
  let v (t) (z : ∀ i, P i) := ultrafilterLimitMean 𝒰 fun i => u (t * θ i, ⟨i, z i⟩)
  have lim t z : Tendsto _ _ (𝓝 (v t z)) := tendsto_ultrafilterLimitMean 𝒰 _ ⟨C, fun _ => b _⟩
  have bd t z : |v t z| ≤ C := Weight.abs_le_const _ fun _ => b _
  refine tendsto_depths (v := fun t => Weight.ulim 𝒰 w (v t)) (.of_forall fun t => Weight.tendsto_ultralimit₃ w (lim t) ⟨C, bd t⟩) (tendsto_of_seq_tendsto fun t l =>
    ((Weight.isSigma_ulim_isLoeb 𝒰 w).lim (fun n => .of_tendsto (f := fun i z => u (t n * θ i, ⟨i, z⟩)) (lim _) ⟨C, bd _⟩) (fun _ => bd _) fun z => ?_).2)
  exact (closed_nhds_basis _).tendsto_right_iff.2 fun s m =>
    (l.eventually (eventually_depths.1 (h z m.1))).mono fun _ => m.2.mem_of_tendsto (lim ..)

end

variable {τ : Scale} {L Ω k k₀ : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k]
  [IsRich k] [Tensor k₀] {S : GenericSurface Ω} (F : Far W) (f : SitedFieldEmbedding S.const.lin (FieldUltrapower F.𝒰 L)) {P : F.I → Type} (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean]
set_option linter.unusedSectionVars false

abbrev fields (i : F.I) : Lin := AtPlace W (F.p i, F.v i)

abbrev toField (i : F.I) : Galois.Point L (fields F i) := toPlace W (F.p i, F.v i)

structure Table where
  value (i) : P i → Member → L.Sub Unit
  on_value (i z m) : On S.sites (value i z m)
  rk_value (i z m) : rk (value i z m) = 1 / 2
  fns : Limit (inMean F.𝒰 w) (fun _ => L) Ω
  member (m) : fns.Rep (S.member m) fun x => value x.1 x.2 m
  const {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) : ∃ c, HasLim c ∧ ulim F.𝒰 c = f C ∧ fns.Rep (S.const.incl C) (c ·.1)

namespace Table
variable {F f w} (𝒯 : Table F f w) {f' : SitedFieldEmbedding S.const.lin k} {f₀ : SitedFieldEmbedding S.const.lin k₀}

instance (z : ∀ i, P i) (m) : HasLim fun i => 𝒯.value i (z i) m := .of_on S.countable fun _ => 𝒯.on_value ..

abbrev seqs : Sample S f where
  P := ∀ i, P i
  value z m := ulim F.𝒰 fun i => 𝒯.value i (z i) m
  on_value _ _ := on_ultralimit (.of_forall fun _ => 𝒯.on_value ..)
  rk_value _ _ := tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp only [𝒯.rk_value, tendsto_const_nhds])

structure IsGeneric (g : SitedFieldEmbedding S.const.lin F.K) : Prop where
  comm {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) : F.limit.point (f C) = g C
  deep : 𝒯.seqs.HasType (.ulim F.𝒰 w)
  shallow : (𝒯.seqs.push F.limit.point g).HasType (.ulim F.𝒰 w)

structure Gives (𝒱 : Valued S f' F.𝒰 (fields F) w) (x : Galois.Point (FieldUltrapower F.𝒰 L) k₀) (σ : SitedFieldEmbedding k₀ k) : Prop where
  value : 𝒱.value = fun i z m => toField F i (𝒯.value i z m)
  lim {ι : Type} [Finite ι] (X : F.I → L.Sub ι) [HasLim X] : (𝒱.lim fun i => toField F i (X i)) = σ (x (ulim F.𝒰 X))
  comm {ι : Type} [Finite ι] (C : S.const.lin.Sub ι) : σ (x (f C)) = f' C

variable {𝒯}

theorem IsGeneric.exists_valued {g} (h : 𝒯.IsGeneric g) {d : Filter ℝ} [d.IsCountablyGenerated] [d.NeBot] {θ : F.I → ℝ} (d0 : ∀ᶠ t in d, 0 < t)
    (θ0 : ∀ᶠ i in F.𝒰, 0 < θ i) (y : Galois.Point (FieldUltraproduct F.𝒰 (fields F)) k) (onto : ∀ {ι : Type} [Finite ι] (Y : k.Sub ι), ∃ X, y X = Y)
    (ty : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X : ∀ i, (fields F i).Sub ι) [HasLim X],
      Tendsto (fun j => test j.1 m (X j.2)) (depths F.𝒰 d θ) (𝓝 (rk ((y (ulim F.𝒰 X)).map m))))
    (x : Galois.Point (FieldUltrapower F.𝒰 L) k₀) (dense : ∀ (ι : Type) [Finite ι], DenseRange fun X : (FieldUltrapower F.𝒰 L).Sub ι => x X)
    (tx : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X : F.I → L.Sub ι) [HasLim X],
      Tendsto (fun j => test j.1 m (toField F j.2 (X j.2))) (depths F.𝒰 d θ) (𝓝 (rk ((x (ulim F.𝒰 X)).map m))))
    (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X, rk ((F.limit.point X).map m) ≤ rk ((x X).map m))
    (comm : ∀ {ι : Type} [Finite ι] (C : S.const.lin.Sub ι), x (f C) = f₀ C) :
    ∃ (σ : SitedFieldEmbedding k₀ k) (𝒱 : Valued S (σ.comp f₀) F.𝒰 (fields F) w), 𝒱.l = depths F.𝒰 d θ ∧ 𝒱.point = y ∧ 𝒯.Gives 𝒱 x σ := by
  let z := y.comp (.uprod F.𝒰 (toField F))
  have hz {ι : Type} [Finite ι] (X : F.I → L.Sub ι) [HasLim X] : z (ulim F.𝒰 X) = y (ulim F.𝒰 fun i => toField F i (X i)) := by simp [z]
  have same {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X) : rk ((z X).map m) = rk ((x X).map m) := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; rw [hz]; exact tendsto_nhds_unique (ty ..) (tx ..)
  obtain ⟨s, hs⟩ := Arithmetic.ArithmeticSynthesis.Onto.exists_point dense z fun _ _ _ _ m X => (same m X).le
  let σ := s.toSitedFieldEmbedding fun ι _ X Y => by
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod]
    exact (dense _).induction_on (X.prod Y) (isClosed_le (by fun_prop) (by have := s.continuous (ι := ι ⊕ ι); fun_prop)) fun X => by rw [hs, same]
  have hσ {ι : Type} [Finite ι] (X : (FieldUltrapower F.𝒰 L).Sub ι) : σ (x X) = z X := hs X
  have pos := depths_pos d0 θ0
  have type := Sample.hasType_push (y := z) (f₂ := σ.comp f₀) h.deep.isContinuous h.comm (fun X => by simp [← hσ, comm]) (fun m X => same m X ▸ le m X)
    (fun t _ _ => (h.deep.meanRank t).le) fun t _ => (h.shallow.meanRank t).ge
  refine ⟨σ, ⟨depths F.𝒰 d θ, tendsto_snd_depths, pos, y, onto, ty, fun i z m => toField F i (𝒯.value i z m), fun _ _ _ => Point.on _ (𝒯.on_value ..),
    by simp [𝒯.rk_value], fun {α} _ p m C _ => ?_⟩, rfl, rfl, rfl, fun X _ => ((hσ _).trans (hz X)).symm, by simp [comm]⟩
  have ae := type.tendsto_excess (Tracks.const (X := Fun.const k (y (ulim F.𝒰 C))) ⟨_, trivial, rfl⟩) (Tracks.sigma fun a => (Tracks.gen (m a)).copy (p a))
  rw [SitedFieldEmbedding.invOn_apply] at ae
  change Tendsto _ _ (𝓝 (exc _ (blockOf (fun m => Fun.map (σ.comp f₀) (S.toFun (S.member m))) p m))) at ae
  generalize exc (Fun.const k (y (ulim F.𝒰 C))) _ = a at ae ⊢
  replace ae := (tendsto_ae_iff (by fun_prop)).1 ae
  refine (ae ▸ tendsto_mean_depths w (fun j => |exc (redMod j.1 (C j.2.1)) (redMod j.1 (blockOf (fun m => toField F _ (𝒯.value _ j.2.2 m)) p m)) - a|)
    (.abs (.sub (Descent.bdd_excess_family (L := fun j : ℝ × Σ i, P i => (fields F j.2.1).Red j.1) _ _) (.const _))) fun v => (Tendsto.sub_const ?_ a).abs).congr'
    (pos.mono fun j p => by simp only [excMod_eq_excess _ _ p])
  let B i := blockOf (fun m => toField F i (𝒯.value i (v i) m)) p m
  refine ((ty (.fst + .snd) fun i => (C i).prod (B i)).sub (ty (1 : Mat (Σ _ : α, Unit) (Σ _ : α, Unit)) B)).congr' (pos.mono fun j p => ?_) |>.mono_right (le_of_eq (congrArg _ ?_))
  · simp only [test_eq_rk _ _ p, Lax.map_prod, ← Lin.Sub.sup_eq_map, Lin.Sub.map_one]; rfl
  · rw [ultralimit_prod₂, Lax.map_prod, ← Lin.Sub.sup_eq_map, Lin.Sub.map_one, ← exc]; simp [B, blockOf, hz]

theorem Gives.values {𝒱 : Valued S f' F.𝒰 (fields F) w} {x} {σ : SitedFieldEmbedding k₀ k} (h : 𝒯.Gives 𝒱 x σ) {A : Ω.Sub ι} {a} (r : 𝒯.fns.Rep A a) :
    𝒱.Values A fun i z => toField F i (a ⟨i, z⟩) := rep_of_near _ fun ε e => by
  let V := 𝒯.fns.comp (l' := inMean 𝒱.l (w ·.2)) (e := fun x => ⟨x.1.2, x.2⟩)
    (tendsto_iff_eventually.2 fun _ k => eventually_inMean.2 ((eventually_inMean.1 k).comp 𝒱.index))
  have le : S.Formula ≤ keeps V 𝒱.stages.value fun x => (redMod x.1.1).comp (toField F x.1.2) := by
    refine Class.adjoin_le.2 ⟨fun ι _ X c => ?_, fun p => ⟨_, V.perm p.1 ⟨_, 𝒯.member p.2, rfl⟩, by simpa [h.value, Valued.Values] using 𝒱.values_member p.1 p.2⟩⟩
    obtain ⟨C, rfl⟩ := S.const.exists_incl c
    obtain ⟨c, _, e, r⟩ := 𝒯.const C
    exact ⟨_, ⟨_, r, rfl⟩, 𝒱.stages.value_const (c := fun j => redMod j.1 (toField F j.2 (c j.2))) (by rw [← h.comm, ← e, ← h.lim]; exact 𝒱.rep _)⟩
  obtain ⟨B, m, d⟩ := S.exists_formula A e
  obtain ⟨b, v, k⟩ := le m
  exact ⟨B, _, k, d.le, ((V.dist ⟨_, r, rfl⟩ v).eventually_le_const d).mono fun x => (((redMod x.1.1).comp (toField F x.1.2)).dist_le ..).trans⟩

end Table
end RankTwoForms.Lift.Near
