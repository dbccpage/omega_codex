import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open Transfer (Grp)

theorem IsUnitaryRepOnSubgroup.induced {G T κ : Type} [Group G] [Fintype T] [Fintype κ] [DecidableEq T] [DecidableEq κ] {S S' : Subgroup G} {τ : G → Matrix κ κ ℂ} (h : IsUnitaryRepOnSubgroup S' τ) (le : S' ≤ S)
    {y : T → G} (m : ∀ t, y t ∈ S) (u : ∀ g ∈ S, ∃! t, g * y t ∈ S') : IsUnitaryRepOnSubgroup S fun g => of fun a b : T × κ => τ ((y a.1)⁻¹ * g * y b.1) a.2 b.2 := by
  have mul (g) (a : g ∈ S) (g') : (of fun a b : T × κ => τ ((y a.1)⁻¹ * (g * g') * y b.1) a.2 b.2) =
      (of fun a b : T × κ => τ ((y a.1)⁻¹ * g * y b.1) a.2 b.2) * of fun a b : T × κ => τ ((y a.1)⁻¹ * g' * y b.1) a.2 b.2 := by
    ext ⟨s, i⟩ ⟨s', j⟩
    obtain ⟨t, p, q⟩ := u _ (S.mul_mem (S.inv_mem (m s)) a)
    simp only [mul_apply, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t (fun t' _ ne => by simp [h.off _ (mt (q t') ne)]) (by simp), ← mul_apply,
      show (y s)⁻¹ * (g * g') * y s' = (y s)⁻¹ * g * y t * ((y t)⁻¹ * g' * y s') by group]
    by_cases c : (y t)⁻¹ * g' * y s' ∈ S'
    · rw [h.mul _ p _ c]
    · rw [h.off _ c, h.off _ (mt (S'.mul_mem_cancel_left p).1 c), Matrix.mul_zero]
  refine ⟨fun g a g' _ => mul g a g', fun g a => ?_, fun g a => ?_⟩
  · have e : (of fun a b : T × κ => τ ((y a.1)⁻¹ * g * y b.1) a.2 b.2)ᴴ = of fun a b : T × κ => τ ((y a.1)⁻¹ * g⁻¹ * y b.1) a.2 b.2 := by
      ext ⟨s, i⟩ ⟨s', j⟩
      simp only [conjTranspose_apply, of_apply]
      rw [← conjTranspose_apply, ← h.inv, show ((y s')⁻¹ * g * y s)⁻¹ = (y s)⁻¹ * g⁻¹ * y s' by group]
    rw [e, ← mul _ (S.inv_mem a), inv_mul_cancel]
    ext ⟨s, i⟩ ⟨s', j⟩
    by_cases c : s = s'
    · simp [c, h.one, one_apply]
    · have : (y s)⁻¹ * y s' ∉ S' := fun p => c ((u _ (S.inv_mem (m s))).unique (by simp) p)
      simp [c, h.off _ this]
  · ext ⟨s, i⟩ ⟨s', j⟩
    have : (y s)⁻¹ * g * y s' ∉ S' := fun p => a ((S.mul_mem_cancel_left (S.inv_mem (m s))).1 ((S.mul_mem_cancel_right (m s')).1 (le p)))
    simp [h.off _ this]

theorem s_extensions : St_extensions := fun D b cA key G k _ K _ h => by
  have : Finite (Emb k K) := Ind.finite_emb
  refine ⟨⟨⟨Fintype.ofFinite _⟩, Classical.axiomOfChoice fun t : Emb k K => D.onto (t.out : GQ)⟩, fun n m A B ρ τ p q => ?_⟩
  have a := (key k _ _ _).1 p
  have c := (key K _ _ _).1 q
  have le : (Gal K).comap D.gal ≤ (Gal k).comap D.gal := Subgroup.comap_mono (CharactersWithLocalConditions.Gal_anti h)
  obtain ⟨res, ind⟩ := G k K h A B n (mat ρ) a.1 c.1 a.2.1 (cA k _ _ _ a)
  refine ⟨res.trans (.trans ⟨fun i z _ => ?_, fun t => ?_⟩ (iso_iff ((on_mat τ).top (f := fun z : Grp D K => z.1) (fun z => z.2) fun _ _ => rfl)
    ((on_mat ρ).top (f := fun z : Grp D K => z.1) (fun z => le z.2) fun _ _ => rfl)).symm), fun y hy => ?_⟩
  · exact ((b.lawsA K).inj _ _ _ _ _ _ c (Transfer.Global.attached_of_trace_eq₂ b cA c.1 (Transfer.isRep_res b h a.2.1) i.fin)).1 rfl z ((Transfer.Global.mem b _).2 z.2)
  · obtain ⟨X, x⟩ := (b.lawsA K).aut _ _ (Transfer.isRep_res b h a.2.1)
    obtain rfl : B = X := ((b.lawsA K).inj _ _ _ _ _ _ c x).2 fun z j => t ⟨z, (Transfer.Global.mem b _).1 j⟩ trivial
    exact cA K _ _ _ x
  have o := (on_mat τ).induced le (y := y) (fun t => by rw [Subgroup.mem_comap, hy]; exact t.out.2) fun g j => by
    have e (t : Emb k K) : g * y t ∈ (Gal K).comap D.gal ↔ (((⟨D.gal g, j⟩ : Gal k)⁻¹ : Gal k) : Emb k K) = t := by
      rw [Subgroup.mem_comap, map_mul, hy]
      conv_rhs => rw [← QuotientGroup.out_eq' t, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact .of_eq (congrArg (fun s : GQ => s * (t.out : GQ) ∈ Gal K) (_root_.inv_inv (D.gal g)).symm)
    exact ⟨_, (e _).2 rfl, fun t j => ((e t).1 j).symm⟩
  refine (ind m (mat τ) y c.2.1 (cA K _ _ _ c) hy).trans (.trans (forall_congr' fun g => imp_congr (Transfer.Global.mem b g) (Eq.congr_right ?_)) (iso_iff (on_mat ρ) o).symm)
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans (Fintype.sum_prod_type' fun t i => mat τ ((y t)⁻¹ * g * y t) i i).symm
  split_ifs with j
  · rfl
  · simp [(on_mat τ).off _ (mt (Transfer.Global.mem b _).2 j)]

end MainClauses.ArithmeticGeometry.Param
