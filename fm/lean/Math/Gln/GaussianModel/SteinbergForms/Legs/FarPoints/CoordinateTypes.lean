import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Values.FixedRatio

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology Lin.Sub
open SteinbergForms.Theta (Config Pattern Family Test HaveSameType)

variable {L : Lin} [World L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {I J ι A : Type} {ε c : ℝ} {d : ℕ} (T : Test (LegField N) ι A)

theorem countAt_mem (x : ι → Family L A) (z) : T.countAt x z ∈ Set.Icc 0 1 := ⟨Config.count_nonneg .., Config.count_le_one ..⟩

theorem countAt_near_leg (e : 0 < ε) : ∃ r > 0, ∀ᶠ z in remote Z, ∀ w, dist w z < r → ∀ x : ι → Family L A, |T.countAt x w - T.countAt x z| ≤ ε := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e T.m
  choose V v h using fun a => germ_near (T.mark a) p
  refine (Metric.mem_nhds_iff.1 (iInter_mem.2 v)).imp fun r => .imp_right fun s => (eventually_all.2 h).mono fun z h w d x => ?_
  obtain ⟨u, rfl⟩ := mul_right_surjective z w
  have m := Set.mem_iInter.1 (@s u (by rwa [Metric.mem_ball, ← dist_mul_right _ _ z, one_mul]))
  exact (Config.dist_count_le ..).trans ((Finset.sum_le_sum fun a _ => h a u (m a)).trans (by simpa using l.le))

variable {z : I → Z} {l : Filter I}

theorem tendsto_countAt_iff (h : Tendsto z l (remote Z)) {Y : I → Fin T.m → L.Sub Unit} (y : ∀ a, Tends l z (Y · a) (T.mark a)) {x : I → ι → Family L A} {r} :
    Tendsto (fun i => T.countAt (x i) (z i)) l (𝓝 r) ↔ Tendsto (fun i => (T.config (x i)).count (Y i)) l (𝓝 r) :=
  (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => Config.dist_count_le ..)
    (by simpa using tendsto_finsetSum .univ fun a _ => (tends_iff h).1 (y a)))).symm

variable {𝒰 : Ultrafilter I} (h : Tendsto z 𝒰 (remote Z))

theorem tendsto_countAt (x : I → ι → Family L A) :
    Tendsto (fun i => T.countAt (x i) (z i)) 𝒰 (𝓝 (T.count (ultra N 𝒰 z h).emb fun l => .ulim 𝒰 (x · l))) := by
  simp only [Test.count, ← ultralimit_germ h]
  exact ((Config.IsLimit.tensor fun b => Config.isLimit_ultralimit (x · (T.label b) (T.degree b))).comap _).tendsto_count fun i a => germ (T.mark a) (z i)

theorem emb_const : (ultra N 𝒰 z h).emb.comp (const N) = .ulim 𝒰 fun _ => (constants L).incl :=
  SitedFieldEmbedding.ext fun _ _ X => emb_fst _ (N.act.constants_le ((constants L).incl_mem X))

variable (N) in
theorem value_ultralimit₂ {x : I → Family L A} {p : Pattern (constants L).lin A} (r : ∀ᶠ i in 𝒰, (p.map (constants L).incl).Regular (x i) d c) :
    ((p.map (const N)).map (ultra N 𝒰 z h).emb).Regular (.ulim 𝒰 x) d c ∧
      ((p.map (const N)).map (ultra N 𝒰 z h).emb).value (.ulim 𝒰 x) = ulim 𝒰 fun i => (p.map (constants L).incl).value (x i) := by
  rw [Pattern.map_map, emb_const]; exact ⟨(Family.isLimit_ultralimit x).regular r, (Family.isLimit_ultralimit x).value r⟩

theorem sameType_ultralimit₂ {𝒱 : Ultrafilter J} {w : J → Z} (k : Tendsto w 𝒱 (remote Z)) {x : I → ι → Family L A} {y : J → ι → Family L A}
    (t : ∀ T : Test (LegField N) ι A, ∃ r, Tendsto (fun i => T.countAt (x i) (z i)) 𝒰 (𝓝 r) ∧ Tendsto (fun j => T.countAt (y j) (w j)) 𝒱 (𝓝 r))
    (p : ι → Pattern (constants L).lin A) (a : ∀ l, ∀ᶠ i in 𝒰, ((p l).map (constants L).incl).Regular (x i l) d c)
    (b : ∀ l, ∀ᶠ j in 𝒱, ((p l).map (constants L).incl).Regular (y j l) d c) :
    SameType ((ultra N 𝒰 z h).emb.transfer (ultra N 𝒱 w k).emb) (fun l => ulim 𝒰 fun i => ((p l).map (constants L).incl).value (x i l))
      fun l => ulim 𝒱 fun j => ((p l).map (constants L).incl).value (y j l) := by
  have s : HaveSameType (ultra N 𝒰 z h).emb (ultra N 𝒱 w k).emb (fun l => .ulim 𝒰 (x · l)) fun l => .ulim 𝒱 (y · l) := fun T =>
    let ⟨_, a, b⟩ := t T; (tendsto_nhds_unique (tendsto_countAt T h x) a).trans (tendsto_nhds_unique b (tendsto_countAt T k y))
  simpa only [id, (value_ultralimit₂ N h (a _)).2, (value_ultralimit₂ N k (b _)).2] using s.sameType (fun l => (p l).map (const N)) id fun l => ⟨d, c, (value_ultralimit₂ N h (a l)).1⟩

end SteinbergForms.Legs
