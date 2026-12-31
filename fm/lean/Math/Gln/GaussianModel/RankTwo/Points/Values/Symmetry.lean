import Gln.GaussianModel.RankTwo.Points.Values.CountableTests
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField Stable

variable {Ω K : Lin} [Tensor Ω] [Tensor K] (S : GenericSurface Ω) {ι α : Type} [Finite ι] [Finite α]

structure Symmetry where
  emb : SitedFieldEmbedding Ω Ω
  member : Member → Member
  bijective : member.Bijective
  emb_member (m) : emb (S.member m) = S.member (member m)
  onto {ι : Type} [Finite ι] (X : Ω.Sub ι) : S.const X ↔ ∃ C, S.const C ∧ emb C = X

@[simps] def Symmetry.mirror : Symmetry S :=
  ⟨S.mirror, Member.mirror, Function.Involutive.bijective Member.mirror_mirror, fun _ => S.mirror_member, S.onto_mirror⟩

@[simps] def Symmetry.act (u : Member) : Symmetry S := ⟨S.act u, (· * u), Group.mulRight_bijective u, fun _ => S.act_member, S.onto_act u⟩

variable [Complete Ω] {S} (σ : Symmetry S) {f f' : SitedFieldEmbedding S.const.lin K}

@[irreducible] def Symmetry.const : SitedFieldEmbedding S.const.lin S.const.lin := (σ.emb.comp S.const.incl).codRestrict S.const fun _ _ X => (σ.onto _).2 ⟨_, S.const.incl_mem X, rfl⟩

@[simp] theorem Symmetry.incl_const (X : S.const.lin.Sub ι) : S.const.incl (σ.const X) = σ.emb (S.const.incl X) := by
  unfold const; exact SitedFieldEmbedding.incl_codRestrict ..

theorem Symmetry.fnOver_emb {X : Ω.Sub ι} (c : S.const X) : fnOver S f (σ.emb X) = Fun.const K (f.comp σ.const (S.const.toLin X)) := by
  rw [← SubField.incl_toLin c, ← σ.incl_const, fnOver_const S f (S.const.incl_mem _), SubField.toLin_incl, SubField.toLin_incl]; rfl

abbrev Sample.twist (Q : Sample S f) (σ : Symmetry S) : Sample S (f.comp σ.const) :=
  ⟨Q.P, fun z m => Q.value z (σ.member m), fun _ _ => Q.on_value .., fun _ _ => Q.rk_value ..⟩

@[simp] theorem Sample.plain_twist (Q : Sample S f) (σ : Symmetry S) (s) : (Q.twist σ).plain s = Q.plain (s.map σ.member) := by
  rw [plain, plain, Multiset.map_map]; rfl

section
variable [Complete K]

theorem Stable.mean_exc_ker_eq_exc_prodKer (f : SitedFieldEmbedding S.const.lin K) {k} (u : Fin k → Member) (C) :
    (late f fun x => exc (x.ker u) (f C)) = exc (prodKer S u S.member) (S.const.incl C) := by
  simp only [Pt.exc_ker_eq_exc_block, Sample.limitMean_excess_block]
  rw [Hom.map_comap, ← excess_map_eq_comap, ← prodKer_eq, ← (fnEmb S f).excess_hom_eq (prodKer S u S.member), map_prodKer, fnEmb_apply S f (S.const.incl C),
    fnOver_const S f (S.const.incl_mem C), SubField.toLin_incl]
  simp only [fnEmb_apply]

theorem Stable.limit_excess_block_le (π : Member → Member) (h : ∀ k (u : Fin k → Member) C, (late f fun x => exc (x.ker (π ∘ u)) (f' C)) = late f' fun x => exc (x.ker u) (f' C))
    (p : α → Perm Site) (m C) : (late f fun x => exc (x.block p (π ∘ m)) C) ≤ late f' fun x => exc (x.block p m) C := by
  have i : (late f).IsMean := inferInstance
  generalize late f = w at h i
  exact (below_of_le (f := f') (w := w.map fun x => ⟨x.value ∘ π, fun _ => x.on_value _, fun _ => x.rk_value _⟩) p m fun k u C => (h k u C).le).le C

theorem Symmetry.mean_exc_block_eq_comp_member (p : α → Perm Site) (m C) :
    (late (f.comp σ.const) fun x => exc (x.block p m) C) = late f fun x => exc (x.block p (σ.member ∘ m)) C := by
  have b {k} (u : Fin k → Member) (C) :
      (late (f.comp σ.const) fun x => exc (x.ker u) (f.comp σ.const C)) = late f fun x => exc (x.ker (σ.member ∘ u)) (f (σ.const C)) := by
    rw [mean_exc_ker_eq_exc_prodKer (f.comp σ.const), mean_exc_ker_eq_exc_prodKer f, σ.incl_const, ← σ.emb.excess_hom_eq, map_prodKer]; simp only [σ.emb_member, prodKer, Function.comp_apply]
  obtain ⟨π, l, r⟩ := Function.bijective_iff_has_inverse.1 σ.bijective
  have := limit_excess_block_le (f := f.comp σ.const) (f' := f) π (fun _ u D => by
    obtain ⟨X, c, e⟩ := (σ.onto _).1 (S.const.incl_mem D)
    obtain rfl : σ.const (S.const.toLin X) = D := S.const.incl.eq_iff.1 (by rw [σ.incl_const, SubField.incl_toLin c, e])
    simpa only [← Function.comp_assoc, r.comp_eq_id, Function.id_comp, SitedFieldEmbedding.comp_apply] using b (π ∘ u) (S.const.toLin X)) p (σ.member ∘ m) C
  rw [← Function.comp_assoc, l.comp_eq_id, Function.id_comp] at this
  exact this.antisymm (limit_excess_block_le (f := f) (f' := f.comp σ.const) σ.member (fun _ u C => by rw [b, SitedFieldEmbedding.comp_apply]) p m C)

theorem Sample.type_twist {Q : Sample S f} {w : Weight Q.P} [w.IsMean]
    (h : TendsToType w.ae (fun _ => (Fun.const K).invOn) Q.value fun m => fnOver S f (S.member m)) (σ : Symmetry S) :
    TendsToType w.ae (fun _ => (Fun.const K).invOn) (Q.twist σ).value fun m => fnOver S (f.comp σ.const) (S.member m) :=
  (Q.twist σ).generic_iff.1 fun _ _ p m C => (Q.generic_iff.2 h p (σ.member ∘ m) C).trans (σ.mean_exc_block_eq_comp_member p m C).symm

end

variable [ValuedField K]

namespace Sample.IsGeneric
variable {Q : Sample S f} {w : Weight Q.P} (h : Q.IsGeneric w) (σ : Symmetry S)
include h

protected theorem twist : (Q.twist σ).IsGeneric w :=
  have := h.isMean
  ⟨this, type_twist h.type σ, fun p x => h.losses p fun a => ((x a).1, σ.member (x a).2)⟩

theorem values_twist {X : Ω.Sub ι} {A} : (Q.twist σ).Values w (fnOver S (f.comp σ.const) X) A ↔ Q.Values w (fnOver S f (σ.emb X)) A := by
  have k {A} (a : (Q.twist σ).Values w (fnOver S (f.comp σ.const) X) A) : Q.Values w (fnOver S f (σ.emb X)) A :=
    ((h.twist σ).tracks_iff.2 a).transport ((fnEmb S f).comp σ.emb) (.id K) tendsto_id
      (fun _ c => (congrArg (Q.Values w · _) (σ.fnOver_emb c)).mpr (Q.values_const w _))
      fun m => (congrArg (fun X => Q.Values w (fnOver S f X) _) (σ.emb_member m)).mpr (Q.values_member w _)
  obtain ⟨B, _, b, -⟩ := (h.twist σ).exists_values (fnOver_mem S _ X)
  exact ⟨k, fun a => ((h.twist σ).values_iff b).2 ((h.values_iff (k b)).1 a)⟩

theorem evaluates_twist {X : Sys Ω} {Y} (x : X.Over S.const ⊤) :
    (Q.twist σ).Evaluates w (sysOver S (f.comp σ.const) X) Y ↔ Q.Evaluates w (sysOver S f (σ.emb.sysMap X)) Y := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have c := (Sys.over_sys.1 x).1
  rw [SitedFieldEmbedding.sysMap_sys, sysOver_sys, sysOver_sys, σ.fnOver_emb c, fnOver_const _ _ c, evaluates_iff, evaluates_iff]
  exact exists₂_congr fun _ _ => and_congr_left' (h.values_twist σ)

theorem isLattice_twist {X : Sys Ω} {M} (x : X.Over S.const ⊤) :
    (Q.twist σ).IsLattice w (sysOver S (f.comp σ.const) X) M ↔ Q.IsLattice w (sysOver S f (σ.emb.sysMap X)) M :=
  exists_congr fun _ => and_congr_left' (h.evaluates_twist σ x)

end Sample.IsGeneric
end RankTwoForms.Points
