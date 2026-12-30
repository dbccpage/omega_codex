import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Points
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.HullInvariance
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.ThetaCodeGaloisExtension
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand FormsAsCovers.Powers RankTwoForms.Slopes SteinbergRankThree.Constants Filter Topology
open GaussianFoundations.Integers (constants)
open Grand.Volume (Rep)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] (F : CoverField L)

class IsCover : Prop where
  out : ∃ (Z : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Z), .of N = F

instance {Z} (N : Integers.Cover (thetaCode L) Z) : IsCover (.of N) := ⟨Z, N, rfl⟩

theorem exists_flow {Z} (N : Integers.Cover (thetaCode L) Z) : ∃ z : ℝ → Z, (∀ t, Z.pos (z t) = t) ∧ Tendsto z (cocompact ℝ) (cocompact Z) ∧
    ∀ ⦃ι : Type⦄ [Finite ι] (t) (A : (CoverField.of N).lin.Sub ι),
      N.act (z t) ((CoverField.of N).incl A) = (CoverField.of N).incl ((CoverField.of N).flow t A) := by
  choose _ z pos e using exists_act_frob N
  exact ⟨z, pos, (tendsto_comap_iff.2 (by simp only [Function.comp_def, pos]; exact tendsto_id)).mono_right (comap_cocompact_le Z.continuous_pos),
    fun _ _ t A => (e t (N.field.incl_mem A)).trans ((CoverField.of N).incl_flow t A).symm⟩

def heightOn (E : SubField L) : Height (E ⊓ constants L) E := ⟨L, .refl _, inf_le_left, And.right⟩

structure CountableSubfieldFamily where
  field : SubField L
  le : field ≤ F.field
  generate : F.field ≤ constants L ⊔ field
  flow_mem {ι : Type} [Finite ι] (t) {A : F.lin.Sub ι} : field (F.incl A) → field (F.incl (F.flow t A))
  rich : (field ⊓ constants L).Rich
  swaps : (field ⊓ constants L).Swaps field
  set : Set (F.lin.Sub Unit)
  countable : set.Countable
  frequently {x : ℝ} : 0 < x → ∃ᶠ P in good (heightOn field) x, Bdl P.A ∧ ht P.A ≤ 2 * x * P.r ∧ ∃ A ∈ set, ∃ g, F.incl (perm g A) = P.A

theorem nonempty_countableSubfieldFamily [IsCover F] : Nonempty (CountableSubfieldFamily F) := by
  classical
  obtain ⟨Z, N, rfl⟩ := IsCover.out (F := F)
  obtain ⟨z, -, -, flow⟩ := exists_flow N
  obtain ⟨E, le, part, gen⟩ := Small.exists_generating_part N
  let Q := {r : ℚ // (0 : ℝ) < r}
  obtain ⟨𝔽, closed, big⟩ := ((SteinbergRankThree.SmallField.frequently_closed (N := N) (q := fun 𝔽 s => ∀ x ε : Q, Small.Serves 𝔽.field x.1 ε.1 s) fun s h =>
    eventually_countable_forall.2 fun x => eventually_countable_forall.2 fun ε => Small.eventually_serves N x.2 ε.2 h).and_eventually
      (SteinbergRankThree.SmallField.eventually_ge part le)).exists
  obtain ⟨D, count, low, -, dense⟩ := 𝔽.isPart.exists_dense
  have : Countable {X : L.Sub Unit // D X} := (count Unit).to_subtype
  choose s serves near using fun (t : Finset {X : L.Sub Unit // D X}) (ε : Q) => closed (t.image (↑)) (ε.1 * ε.1 / 24) (by have := ε.2; positivity)
  choose pad spec using fun p : _ × Q × Q => serves p.1 p.2.1 p.2.2 p.2.1
  refine ⟨⟨𝔽.field, 𝔽.le, gen.trans (sup_le_sup_left big _), fun t A a => flow t A ▸ 𝔽.act_mem _ a, Small.rich_const 𝔽, 𝔽.swaps,
    .range fun p => N.field.toLin (pad p).A, Set.countable_range _, fun {x} x0 e => ?_⟩⟩
  obtain ⟨t, R, η, count, η0, fine⟩ := exists_fine (Small.rich_const 𝔽) e
  obtain ⟨δ, δ0, even, (le : δ ≤ _), (tiny : δ ≤ _), thick⟩ := RankTwoForms.Slopes.exists_small <| (eventually_even (L := L) x0 η0).and <| (small (ε := η / 2) id).and <|
    (small (ε := x) id).and <| t.eventually_all.2 fun Y _ => eventually_imp_distrib_left.2 fun l : rk Y < 1 => small id (sub_pos.2 l)
  obtain ⟨ε, ε0, εδ⟩ := exists_rat_btwn (half_pos δ0)
  obtain ⟨y, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right x ε0)
  have close : ∀ᶠ T : Finset {X : L.Sub Unit // D X} in atTop, ∀ Y ∈ t, 𝔽.field Y → ∃ X ∈ T, ∃ g, dist Y (perm g X.1) < (ε : ℝ) * ε / 24 := by
    refine t.eventually_all.2 fun Y _ => eventually_imp_distrib_left.2 fun m => ?_
    obtain ⟨g, X, x, d⟩ := dense m (ε * ε / 24) (by positivity)
    filter_upwards [eventually_ge_atTop {⟨X, x⟩}] with T l using ⟨⟨X, x⟩, Finset.singleton_subset_iff.1 l, g, d⟩
  obtain ⟨T, close⟩ := close.exists
  let i : _ × Q × Q := (T, ⟨ε, ε0⟩, ⟨y, x0.trans lo⟩)
  obtain ⟨V, D, p, v, steady, D0, even', flat⟩ := spec i
  obtain ⟨g, -, off⟩ := Maass.exists_perm_off (X := (⊤ : L.Sub Unit)) count (Class.top _) (pad i).A
  have st := HasFewerSections.perm g steady.bdl
  replace steady : Steady x δ st.pad := (st.steady steady).mono (by rw [abs_of_pos (sub_pos.2 lo)]; dsimp only [i]; linarith)
  have εη : ε ≤ η := by linarith
  refine fine st.pad ⟨𝔽.field.perm_mem g p, off, even _ steady,
    le_trans (by simp; linarith) (steady.sub_h0_le_auxTerm_for_cost (fun _ => And.right) (Class.bot _) (On.indep_compl (Class.bot _) off) x0.le), fun Y m f l => ?_⟩
    ⟨steady.bdl, steady.ht_le.trans (mul_le_mul_of_nonneg_right (by linarith) st.pad.r_pos.le), _, ⟨i, rfl⟩, g,
      (N.field.incl.map_perm ..).trans (congrArg _ (N.field.incl_toLin (𝔽.le p)))⟩
  obtain ⟨W, w, u', d'⟩ := close Y m f
  obtain ⟨X, mem, u, d⟩ := near T ⟨ε, ε0⟩ W (Finset.mem_image_of_mem _ w) (low W.2)
  have ov {A : L.Sub Unit} (a : 𝔽.field A) (l : rk A < 1) : (sys ⊤ A).Over (𝔽.field ⊓ constants L) 𝔽.field := Sys.over_sys.2 ⟨Class.top _, a, by simpa⟩
  have eq g (A : L.Sub Unit) : sys ⊤ (perm g A) = sys ⊤ A := by simpa using sys_perm g ⊤ A
  have o := ((ov f l).mul (ov p (pad i).rk_lt)).mul (ov v V.rk_lt)
  have κ := (mul_pos (pad i).κ_pos D0).le
  refine ⟨_, D, ov v V.rk_lt, D0, ((even_top (heightOn 𝔽.field) v).2 even').mono εη εη, ?_⟩
  rw [HasFewerSections.pad_A, HasFewerSections.pad_κ, eq, Flat, Small.hull_small 𝔽 o κ, Small.hull_small 𝔽 o (by positivity), ← eq u'⁻¹ Y, ← eq u⁻¹]
  refine (flat X mem _ (by rw [Emb.rk_eq, Emb.rk_eq]; exact le_trans (by dsimp [i]; linarith) (thick Y m l)) ?_).mono κ εη
  rw [← (perm u).dist_eq, perm_perm_inv]
  rw [← (perm u'⁻¹).dist_eq, perm_inv_perm] at d'
  exact (dist_triangle _ W.1 _).trans (by dsimp only [i] at d ⊢; linarith)

def coverSubfieldFamily [IsCover F] : CountableSubfieldFamily F := (nonempty_countableSubfieldFamily F).some

def legProductSystems : Set (Sys F.Sq) := ⋃ _ : IsCover F, .image2 (fun A B => sys ⊤ (F.leg₁ A) * sys ⊤ (F.leg₂ B)) (coverSubfieldFamily F).set (coverSubfieldFamily F).set

def stock : Set (Finset (Op F.Sq)) :=
  (fun X => Classical.epsilon fun S => ∃ Q, Sys.Over Q F.sqConsts F.sqConsts ∧ Rep F.sqConsts (X * Q) S ∧ 1 ∈ S) '' legProductSystems F

theorem countable_stock : (stock F).Countable := 
  (Set.countable_iUnion fun _ : IsCover F => (coverSubfieldFamily F).countable.image2 (coverSubfieldFamily F).countable _).image _

def IsInCountableFamilyOrbit (S : Finset (Op F.Sq)) : Prop := ∃ V ∈ stock F, ∃ g : Laurent.Sym, g • V = S

structure KeepsHeights (γ : SitedFieldEmbedding F.Sq F.Sq) : Prop where
  const {ι : Type} [Finite ι] {A : F.Sq.Sub ι} : F.sqConsts A → F.sqConsts (γ A)
  leg (b) (A : F.lin.Sub Unit) : ∃ B, γ (cond b F.leg₁ F.leg₂ A) = cond b F.leg₁ F.leg₂ B ∧ (Bdl (F.incl A) → Bdl (F.incl B) ∧ ht (F.incl B) ≤ ht (F.incl A))

def Sized (X : Sys F.Sq) (s : ℝ) : Prop := ∀ ⦃γ⦄, KeepsHeights F γ → F.sqSizes.Size (Count.sysMap γ X) s

variable {F}

theorem Sized.size {X s} (h : Sized F X s) : F.sqSizes.Size X s := by simpa [Count.sysMap] using h (γ := .id _) ⟨id, fun _ A => ⟨A, rfl, (⟨·, le_rfl⟩)⟩⟩

theorem Sized.mono {X s t} (h : Sized F X s) (l : s ≤ t) : Sized F X t := fun _ k => (h k).mono l

theorem Sized.mul {X Y s t} (x : Sized F X s) (y : Sized F Y t) : Sized F (X * Y) (s + t) := fun _ k => by rw [_root_.map_mul]; exact (x k).mul (y k)

theorem IsInCountableFamilyOrbit.copy {S} (g : Laurent.Sym) : IsInCountableFamilyOrbit F S → IsInCountableFamilyOrbit F (g • S) | ⟨V, m, h, e⟩ => ⟨V, m, g * h, by rw [mul_smul, e]⟩

theorem exists_stock {X} (m : X ∈ legProductSystems F) (o : X.Over F.sqConsts ⊤) :
    ∃ S, IsInCountableFamilyOrbit F S ∧ ∃ Q, Sys.Over Q F.sqConsts F.sqConsts ∧ Rep F.sqConsts (X * Q) S ∧ 1 ∈ S :=
  ⟨_, ⟨_, ⟨X, m, rfl⟩, 1, one_smul ..⟩,
    Classical.epsilon_spec (p := fun S => ∃ Q, Sys.Over Q F.sqConsts F.sqConsts ∧ Rep F.sqConsts (X * Q) S ∧ 1 ∈ S) (exists_comm.1 (Volume.exists_rep o))⟩

end FormsAsCovers.Summit.Closed
