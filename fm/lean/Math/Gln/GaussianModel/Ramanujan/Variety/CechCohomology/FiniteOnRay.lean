import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function Filter
variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {g e : X.G} {ι : Type}

def FiniteOnRay (M : X.Mod) (g e : X.G) : Prop := ∃ S : Submodule X.A M, S.FG ∧ ∀ n : ℕ, ∀ m ∈ M.deg (g + n • e), m ∈ S

namespace FiniteOnRay

theorem of_step (fg : (M.deg g).FG) (h : ∀ n : ℕ, ∀ m ∈ M.deg (g + n • e + e), m ∈ Submodule.span X.A (M.deg (g + n • e))) : M.FiniteOnRay g e := by
  refine ⟨.span X.A (M.deg g), fg.span, fun n => ?_⟩
  induction n with
  | zero => exact fun m hm => Submodule.subset_span (by simpa using hm)
  | succ n ih => exact fun m hm => Submodule.span_le.2 ih (h n m (by rwa [add_assoc, ← succ_nsmul]))

variable [IsNoetherianRing X.A]

theorem fg (h : M.FiniteOnRay g e) : (Submodule.span X.A {m | ∃ n : ℕ, m ∈ M.deg (g + n • e)}).FG :=
  let ⟨_, fg, l⟩ := h
  fg.of_le (Submodule.span_le.2 fun m ⟨n, h⟩ => l n m h)

theorem of_maps [Finite ι] (h : N.FiniteOnRay g e) (u : ι → (M ⟶ N)) (inj : ∀ d, ∀ m ∈ M.deg d, (∀ j, u j m = 0) → m = 0) : M.FiniteOnRay g e := by
  obtain ⟨S, fg, l⟩ := h
  exact ⟨.comap (piLift u).hom (.pi .univ fun _ => S), Submodule.fg_of_fg_map_injective _
    ((injective_iff (piLift u)).2 fun d m hm e => inj d m hm (congrFun e)) ((Submodule.fg_pi fun _ => fg).of_le (Submodule.map_comap_le ..)),
    fun n m hm j _ => l n _ ((u j).map_mem hm)⟩

theorem of_injective (h : N.FiniteOnRay g e) (u : M ⟶ N) (inj : Function.Injective u.hom) : M.FiniteOnRay g e :=
  h.of_maps (fun _ : Unit => u) fun _ _ _ z => (map_eq_zero_iff _ inj).1 (z ())

theorem of_exact (hM : M.FiniteOnRay g e) (hP : P.FiniteOnRay g e) (u : M ⟶ N) (v : N ⟶ P) (ex : Function.Exact u.hom v.hom) : N.FiniteOnRay g e := by
  have fg : ((Submodule.span X.A {m | ∃ n : ℕ, m ∈ N.deg (g + n • e)}).map v.hom).FG :=
    hP.fg.of_le (Submodule.map_span_le .. |>.2 fun m ⟨n, h⟩ => Submodule.subset_span ⟨n, v.map_mem h⟩)
  rw [Submodule.map_span] at fg
  obtain ⟨t, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
  obtain ⟨s, l, fin, im⟩ := t.finite_toSet.exists_subset_finite_image_eq sub
  have : N.Homog (.span X.A s) := N.homog_span fun m h => let ⟨_, h⟩ := l h; ⟨_, h⟩
  obtain ⟨S, fg, hS⟩ := hM
  refine ⟨.span X.A s ⊔ S.map u.hom, (Submodule.fg_span fin).sup (fg.map _), fun n m hm => ?_⟩
  obtain ⟨a, ha, z⟩ : v m ∈ (Submodule.span X.A s).map v.hom := by
    rw [Submodule.map_span, im, ← eq]; exact Submodule.subset_span ⟨m, ⟨n, hm⟩, rfl⟩
  obtain ⟨b, hb, z⟩ := exists_preimage u (sub_mem hm (N.proj_mem _ a)) ((ex _).1 (by rw [map_sub, ← proj_hom, z, P.proj_of_mem (v.map_mem hm), sub_self]))
  exact Submodule.mem_sup.2 ⟨_, N.proj_mem_of_mem ha _, _, ⟨b, hS n b hb, z⟩, add_sub_cancel ..⟩

theorem exists_null (h : M.FiniteOnRay g e) (he : X.Ample e) :
    ∃ (S : Submodule X.A M) (_ : M.Homog S), S.FG ∧ X.Null (M ⧸ S) ∧ ∀ n : ℕ, (M.quot S).deg (g + n • e) = ⊥ := by
  let S := Submodule.span X.A {m | ∃ n : ℕ, m ∈ M.deg (g + n • e)}
  have : M.Homog S := M.homog_span fun _ ⟨_, h⟩ => ⟨_, h⟩
  have z (n : ℕ) : (M.quot S).deg (g + n • e) = ⊥ := eq_bot_iff.2 <| by
    rintro _ ⟨m, hm, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨n, hm⟩)
  refine ⟨S, this, h.fg, (M.quot S).null_iff.2 (Set.eq_empty_of_forall_notMem fun x => (M.quot S).notMem_supp_of_deg fun d m hm => ?_), z⟩
  obtain ⟨n, a, ha, l⟩ := (he x (g - d)).exists
  exact ⟨a, l, (z n).le ((M.quot S).smul_mem' ha hm)⟩

theorem coherent (h : M.FiniteOnRay g e) (he : X.Ample e) : X.Coherent M := let ⟨S, _, a, b, _⟩ := h.exists_null he; ⟨S, a, b⟩

theorem eventually_good [X.Projective] (h : M.FiniteOnRay g e) (he : X.Polarises e) : ∀ᶠ n : ℕ in atTop, M.Good (g + n • e) := by
  obtain ⟨S, _, fg, null, z⟩ := h.exists_null he.ample
  have := Module.Finite.iff_fg.2 fg
  exact (he.eventually_good (M.sub S) g).mono fun n h => good₂ (f := M.incl S) (g := M.toQuot S) S.injective_subtype
    (LinearMap.exact_subtype_mkQ S) S.mkQ_surjective h ((good_of_null null).2 (z n))

end FiniteOnRay
end RamanujanBound.Variety.Mod
