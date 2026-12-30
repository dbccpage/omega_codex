import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.ThinKernels
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.CountableClosure
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.HullInvariance

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms.Slopes Lin.Sub Filter Topology

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (𝔽 : SmallField N) {Λ : ℝ}

def height : Height (𝔽.field ⊓ constants L) 𝔽.field := ⟨L, .refl _, inf_le_left, And.right⟩

theorem rich_const : (𝔽.field ⊓ constants L).Rich := ⟨𝔽.packings, 𝔽.swaps.mono le_rfl inf_le_left⟩

variable [Integers.Large L]

theorem neutral_of_act {X : L.Sub Unit} (x : N.field X) (h : ∀ z, N.act z X = X) : Neutral X := by
  obtain ⟨L', _, C, -⟩ := exists_realisation_rich_constants N
  exact C.ext.neutral_iff.1 (C.curve.C.neutral (const_of_fixed _ (C.alg x) fun z => by rw [C.tr_ext x, h]))

theorem rawHull_small {K : Lin} [Tensor K] [Complete K] {k : SubField K} (j : PartialFieldEmb 𝔽.field K) (ρ : Galois.Action Z K)
    (into : ∀ X : L.Sub Unit, 𝔽.field X → Neutral X → k (j X)) (fix : ∀ z (X : K.Sub Unit), k X → ρ z X = X)
    (act : ∀ z (X : L.Sub Unit), 𝔽.field X → ρ z (j X) = j (N.act z X)) {S A : L.Sub Unit} (s : 𝔽.field S) (a : 𝔽.field A) (l : 0 ≤ Λ) :
    rawHull k Λ (j S) (j A) = rawHull (𝔽.field ⊓ constants L) Λ S A :=
  rawHull_equivariant j ρ inf_le_left (fun X x => into X x.1 x.2) fix (fun z X x => ⟨_, 𝔽.act_mem z x, (act z X x).symm⟩)
    (fun X x h => ⟨x, neutral_of_act (𝔽.le x) fun z => (j.eq_iff (𝔽.act_mem z x) x).1 ((act z X x).symm.trans (h z))⟩) s a l

theorem hull_small {X : Sys L} (o : X.Over (𝔽.field ⊓ constants L) 𝔽.field) (l : 0 ≤ Λ) : X.hull (𝔽.field ⊓ constants L) Λ = X.hull (constants L) Λ := by
  let F := N.field
  let ρ : PAction Z F := ⟨N.act, fun z _ => N.act.mem z, N.act.one_apply, fun z u _ => N.act.mul_apply z u, N.act.continuous⟩
  have incl {X : L.Sub Unit} (x : 𝔽.field X) : F.incl (F.toLin.restrict 𝔽.le X) = X := F.incl_toLin (𝔽.le x)
  refine congrArg (· / _) <| (rawHull_small 𝔽 (k := (constants L).preimage F.incl) (F.toLin.restrict 𝔽.le) ρ.toAction
    (fun X x n => show Neutral (F.incl _) from (incl x).symm ▸ n) (fun z X n => F.incl.eq_iff.1 ((ρ.incl_toAction ..).trans (N.act.const z n)))
    (fun z X x => F.incl.eq_iff.1 (by rw [ρ.incl_toAction, incl x, incl (𝔽.act_mem z x)])) o.source.1 o.kernel l).symm.trans <|
      unnormalisedHull_emb F.toLin N.act.constants_le (fun K => ⟨fun c => ⟨_, c, by simp⟩, ?_⟩) (𝔽.le o.source.1) (𝔽.le o.kernel) _
  rintro ⟨K, c, rfl⟩
  exact show Neutral (F.incl _) from (F.incl_toLin (N.act.constants_le c)).symm ▸ c

variable (N) in
theorem frequently_good : ∃ᶠ 𝔽 : SmallField N in atTop, ∀ x > 0, (good (height 𝔽) x).NeBot := by
  refine (SmallField.frequently_closed (q := fun 𝔽 s => ∀ x ε : {r : ℚ // (0 : ℝ) < r}, Serves 𝔽.field x ε s) fun s h =>
    eventually_countable_forall.2 fun x => eventually_countable_forall.2 fun ε => eventually_serves N x.2 ε.2 h).mono fun 𝔽 closed x x0 =>
      (frequently_true_iff_neBot _).1 fun e => ?_
  obtain ⟨t, R, η, count, η0, fine⟩ := exists_fine (rich_const 𝔽) e
  obtain ⟨δ, δ0, even, (le : δ ≤ _), thick⟩ := exists_small <| (eventually_even (L := L) x0 η0).and <| (small (ε := η / 2) id).and <|
    t.eventually_all.2 fun Y _ => eventually_imp_distrib_left.2 fun l : rk Y < 1 => small id (sub_pos.2 l)
  obtain ⟨ε, ε0, εδ⟩ := exists_rat_btwn (half_pos δ0)
  obtain ⟨y, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right x ε0)
  obtain ⟨s, serves, near⟩ := closed t (ε * ε / 12) (by positivity)
  obtain ⟨P, V, D, p, v, steady, D0, even', flat⟩ := serves ⟨y, x0.trans lo⟩ ⟨ε, ε0⟩
  obtain ⟨g, -, off⟩ := Maass.exists_perm_off (X := (⊤ : L.Sub Unit)) count (Class.top _) P.A
  have st := HasFewerSections.perm g steady.bdl
  replace steady : Steady x δ st.pad := (st.steady steady).mono (by rw [abs_of_pos (sub_pos.2 lo)]; dsimp; linarith)
  have εη : ε ≤ η := by linarith
  refine fine st.pad ⟨𝔽.field.perm_mem g p, off, even _ steady,
    le_trans (by simp; linarith) (steady.sub_h0_le_auxTerm_for_cost (fun _ => And.right) (Class.bot _) (On.indep_compl (Class.bot _) off) x0.le), fun Y m f l => ?_⟩ trivial
  obtain ⟨X, mem, u, d⟩ := near Y m f
  have ov {A : L.Sub Unit} (a : 𝔽.field A) (l : rk A < 1) : (sys ⊤ A).Over (𝔽.field ⊓ constants L) 𝔽.field := Sys.over_sys.2 ⟨Class.top _, a, by simpa⟩
  have eq g (A : L.Sub Unit) : sys ⊤ (perm g A) = sys ⊤ A := by simpa using sys_perm g ⊤ A
  have o := ((ov f l).mul (ov p P.rk_lt)).mul (ov v V.rk_lt)
  have κ := (mul_pos P.κ_pos D0).le
  refine ⟨_, D, ov v V.rk_lt, D0, ((even_top (height 𝔽) v).2 even').mono εη εη, ?_⟩
  rw [HasFewerSections.pad_A, HasFewerSections.pad_κ, eq, Flat, hull_small 𝔽 o κ, hull_small 𝔽 o (by positivity), ← eq u⁻¹ Y]
  exact (flat X mem _ (by rw [Emb.rk_eq]; exact le_trans (by dsimp; linarith) (thick Y m l)) (by rw [← (perm u).dist_eq]; simpa using d.le)).mono κ εη

end SteinbergRankThree.Constants.Small
