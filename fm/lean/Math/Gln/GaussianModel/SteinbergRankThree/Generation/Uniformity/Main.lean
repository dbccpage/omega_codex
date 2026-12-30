import Gln.GaussianModel.SteinbergRankThree.Generation.Uniformity.BoundedFunctions
import Gln.GaussianModel.SteinbergRankThree.Generation.Uniformity.TameFamilies
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Main
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real CoordinateGeneration TopologicalSpace

variable {Ω : Lin} {G : HaarGroup} {P J ι κ : Type} [MulAction G P] [Finite ι] [Finite κ]

theorem CoordinateGeneration.map_pi_of_injective {f : ι → κ} (i : f.Injective) (A : κ → Ω.Sub Unit) :
    (Lin.Sub.pi A).map (.pull (Prod.map f id)) = .pi fun a => A (f a) := by
  ext x
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_pi]
  refine ⟨by rintro ⟨y, h, rfl⟩ a; simpa using h (f a), fun h =>
    ⟨fun p => Function.extend f (fun a => x (a, ())) 0 p.1, fun k => ?_, by ext; simp [i.extend_apply]⟩⟩
  obtain ⟨a, rfl⟩ | n := em (∃ a, f a = k)
  · simpa [i.extend_apply] using h a
  · simp only [Function.extend_apply' _ _ _ n]; exact zero_mem (A k)

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {S : Surface Ω G P} {v : S.Var} {H : Set G}

theorem CoordinateGeneration.field_le_span (h : HasTests v.frames H v.pt) {B : J → Ω.Sub Unit} (b : ∀ j, v.field (B j))
    (moves : ∀ g ∈ H, g ≠ 1 → ∃ j, v.act g (B j) ≠ B j) {l : Filter ℝ} [l.NeBot] (small : l ≤ 𝓝[>] 0)
    (varies : ∀ 𝔽 : SubField Ω, (∀ j, 𝔽 (B j)) → Varies v 𝔽 l) :
    v.field.toClass ≤ v.const.span fun p : J × ℕ => v.act (denseSeq G p.2) (B p.1) := by
  let A (p : J × G) := v.act p.2 (B p.1)
  have le : v.const.adjoin A ≤ v.field := SubField.adjoin_le.2 ⟨v.const_le, fun _ => v.act.mem _ (b _)⟩
  have mem (j) : v.const.adjoin A (B j) := v.act.one_apply (b j) ▸ v.const.adjoin_self A (j, 1)
  have e := generates h ⟨v.const.le_adjoin A, le, fun {g _} _ => PartialFieldEmb.mem_of_adjoin ((v.act g).restrict le)
    (fun X c => SubField.adjoin_const ((v.act_const g c).symm ▸ c : v.const (v.act g X)))
    fun p => (v.act.mul_apply p.2 g (b p.1) ▸ v.const.adjoin_self A (p.1, p.2 * g) : v.const.adjoin A (v.act g (A p))),
    fun m n => let ⟨j, k⟩ := moves _ m n; ⟨_, mem j, k⟩, l, ‹_›, small, varies _ mem⟩
  refine le_trans (congrArg SubField.toClass e).ge (SubField.adjoin_le_class (Class.closed_span _ _) (Class.le_span _ _) fun q ⟨j, g⟩ => ?_)
  refine (Class.closed_span _ _).of_dist fun ε p => ?_
  obtain ⟨Θ, c, -, d⟩ := v.rich.constantElement_iff_exists_packing.1 (v.field_le_overfield_const (v.act.mem g (b j))) q ε p
  refine ⟨Θ.relImage (v.act g (B j)), Class.relImage _ (Class.le_span _ _ c) ?_, ?_⟩
  · exact (denseRange_denseSeq G).induction_on g ((Class.closed_span _ _ Unit).preimage (v.act.continuous (b j))) fun n =>
      Class.span_self _ (fun p : J × ℕ => v.act (denseSeq G p.2) (B p.1)) (j, n)
  · rw [dist_comm]; convert d using 2; ext; simp [mem_turn, Lin.Sub.Rel, Unique.forall_iff]

namespace Surface.Var.Symmetries
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Symmetries Φ)

structure Tame (B : Ω.Sub Unit) : Prop where
  bounded : R.Bounded B
  slow : ∀ ε > 0, ∀ᶠ β in thin G, ∃ w, ∀ s, (v.jetGauge (exp s * w) (exp s • β)).IsBoundedOnFrames (R.act (R.Fr s) B) ε

variable {R} in
theorem Tame.flow {B} (b : R.Tame B) : v.Tame exp fun s => R.act (R.Fr s) B := by
  refine ⟨fun ε p => ?_, fun ε p => (b.slow ε p).mono fun β ⟨w, h⟩ => (eventually_ge_atTop w).mono fun W l s =>
    ⟨(h s).1, fun T m => (h s).2 T ⟨m.1, m.2.1, le_trans (by gcongr) m.2.2⟩⟩⟩
  obtain ⟨C, h⟩ := (bounded_iff_gauge.1 b.bounded).2 1
  simp only [one_mul] at h
  filter_upwards [(tendsto_id.atTop_mul_const p).eventually_ge_atTop C] with w (l : C ≤ w * ε) s
  exact ⟨(h s).1, fun T m o => ((h s).2 T ⟨m.1, T.width_pos.le⟩ o).trans (by rw [mul_comm, mul_assoc]; gcongr)⟩

variable (b : S.Boxed) (h : HasTests v.frames H v.pt) (top : ∀ w > 0, ∃ T ∈ v.frames, T.width = w ∧ T.space = ⊤)
  (n : ∃ g ∈ H, g ≠ 1) (moves : ∀ g ∈ H, g ≠ 1 → ∃ B, R.Tame B ∧ v.act g B ≠ B)
include b h top n moves

theorem exists_bounded_generator {T : ℝ → Frame Ω G P} {w ε : ℝ} (m : ∀ s, T s ∈ v.frames) (wd : ∀ s, (T s).width = exp s * w)
    (sp : ∀ s, (T s).space = ⊤) (ψ : Profile G) (p : 0 < ε) : ∃ (ι : Type) (_ : Finite ι) (B : Ω.Sub ι), R.Bounded B ∧
      ∀ s, ∃ X, v.const X ∧ dist ((T s).K v.pt (exp s • ψ)) (relImage X (R.act (R.Fr s) B)) < ε := by
  classical
  obtain ⟨J, _, B, tame, moves⟩ : ∃ (J : Type) (_ : Countable J) (B : J → _), (∀ j, R.Tame (B j)) ∧ ∀ g ∈ H, g ≠ 1 → ∃ j, v.act g (B j) ≠ B j := by
    choose B tame ne using fun g : {g // g ∈ H ∧ g ≠ 1} => moves g g.2.1 g.2.2
    obtain ⟨J, c, e⟩ := isOpen_iUnion_countable (fun j => {g | v.act g (B j) ≠ B j}) fun j =>
      isOpen_ne_fun (v.act.continuous (R.field_le (tame j).1.1)) continuous_const
    exact ⟨J, c, (B ·), (tame ·), fun g m n => let ⟨j, k, h⟩ := Set.mem_iUnion₂.1 (e.ge (Set.mem_iUnion_of_mem _ (ne ⟨g, m, n⟩))); ⟨⟨j, k⟩, h⟩⟩
  choose φ _ act using R.translate
  have mem (j s) := R.act.mem (R.Fr s) (tame j).1.1
  have field (j s) := R.field_le (mem j s)
  have comm (j s g) : R.act (R.Fr s) (R.act (φ g) (B j)) = v.act g (R.act (R.Fr s) (B j)) := by
    rw [← act g (mem j s), ← R.act.mul_apply _ _ (tame j).1.1, ← R.Fr_comm, R.act.mul_apply _ _ (tame j).1.1]
  let A (a : (J × ℕ) × ℕ) := R.act (R.Fr (-a.1.2)) (R.act (φ (denseSeq G a.2)) (B a.1.1))
  have bdd (a) : R.boundedClass (A a) := boundedClass_act (boundedClass_act (tame _).1 _) _
  by_contra! bad
  choose s bad using fun i : Finset (((J × ℕ) × ℕ) × ℕ) => bad _ _ (.pi fun a : i => A a.1.1) (R.boundedClass.pi fun _ => bdd _)
  obtain ⟨𝒰, large⟩ := exists_ultrafilter_le (atTop : Filter (Finset (((J × ℕ) × ℕ) × ℕ)))
  obtain ⟨Λ⟩ := v.nonempty_limit 𝒰 b top fun i => exp_pos (s i)
  have flow (j) := (tame j).flow.comp fun a : ℕ × _ => s a.2 + -a.1
  simp only [exp_add] at flow
  have lim (a : J × ℕ) := Λ.field_ultralimit_of_tame (((flow a.1).comp (a.2, ·)).of_mul (fun _ => exp_pos _) (exp_pos (-a.2)))
  have move (a : J × ℕ) := Λ.act_ultralimit (fun _ => field _ _) (lim a)
  have far (j s g) : dist (R.act (R.Fr s) (B j)) (v.act g (R.act (R.Fr s) (B j))) = dist (B j) (v.act g (B j)) := by
    rw [← comm, PartialRankEmbedding.dist_eq _ (tame j).1.1 (R.act.mem _ (tame j).1.1), act g (tame j).1.1]
  have le := field_le_span (Λ.hasTests_rescaled_limit h) lim (fun g m n => let ⟨j, ne⟩ := moves g m n; ⟨(j, 0), by
      rw [move]; exact (dist_pos.1 ((dist_pos.2 ne.symm).trans_le (le_dist_ultralimit (.of_forall fun _ => (far ..).ge)))).symm⟩)
    (tendsto_exp_atBot_nhdsGT.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) fun 𝔽 f =>
      let ⟨g, m, n⟩ := n; let ⟨j, ne⟩ := moves g m n
      Λ.varies (B := fun (k : ℕ) i => R.act (R.Fr (s i + -k)) (B j)) _ (fun _ => exp_pos _) (dist_pos.2 ne.symm) (flow j) (fun k => f (j, k))
        fun _ _ => (far j _ g).ge
  obtain ⟨U, u, -⟩ := Frame.exists_isLim 𝒰 (by simpa [wd] using (T 0).width_pos) (fun i => wd (s i))
    (Set.countable_iUnion fun i => (T (s i)).countable) (Set.subset_iUnion _) one_pos (by simp [sp])
  obtain ⟨_, y, d⟩ := Class.closure_iff.1 (le (Λ.var.field_K (Λ.frames.2 ⟨_, fun _ => m _, u⟩) ψ)) ε p
  obtain ⟨k, a, _, c, rfl⟩ := Class.adjoin_iff_pi.1 y
  obtain ⟨X, _, x, rfl⟩ := Λ.const.le c
  simp only [move, u.K, Λ.pt] at d
  rw [← ultralimit_pi fun i e => v.act (denseSeq G (a e).2) (R.act (R.Fr (s i + -(a e).1.2)) (B (a e).1.1)), ← ultralimit_relImage] at d
  obtain ⟨i, d, sub⟩ := (((tendsto_dist_ultralimit ..).eventually_lt_const d).and
    (large (eventually_all.2 fun e => eventually_finset_mem_atTop (a e, e.1)))).exists
  let f (e) : i := ⟨_, sub e⟩
  refine (bad i ((X i).relComp (relOfMat (.pull (Prod.map f id)))) (Class.relComp _ (x i) (Class.relOfMat _))).not_gt ?_
  rw [relImage_relComp, relImage_relOfMat, PHom.map_pi _ fun _ => (bdd _).1, map_pi_of_injective (f := f) fun _ _ e => Fin.ext congr(($e).1.2)]
  simp only [← comm] at d
  simpa only [A, f, add_comm (s i), R.Fr_add, R.act.mul_apply _ _ (R.act.mem _ (tame _).1.1)] using d

theorem generates_of_tame : R.Generates := by
  intro w ψ p _ _ ε e
  choose T m wd sp using fun s => top _ (mul_pos (exp_pos s) p)
  obtain ⟨ι, _, B, b, k⟩ := R.exists_bounded_generator b h top n moves m wd sp ψ e
  refine ⟨ι, _, B, b, fun s => ⟨_, m s, wd s, (k s).imp fun X ⟨x, d⟩ => ⟨x, fun _ _ => ?_⟩⟩⟩
  have ne := sp s ▸ (T s).space_ne_bot
  refine ⟨⊤, ⊤, relOfMat 1, Class.top _, Class.top _, Class.relOfMat _, Class.top _, Class.top _, ne, ne, ?_, by simpa [sp] using d.le⟩
  constructor <;> simp [sp, ← relPreimage_top, ← relImage_top, ← relImage_bot, ← relPreimage_bot]

end Surface.Var.Symmetries
end SteinbergRankThree
