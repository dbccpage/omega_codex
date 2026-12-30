import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.GenericJets.DenseSections
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.GenericJets.Normalisation
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Cover.SparseSubsystems
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter

namespace Flat

variable {Ω : Lin} [Tensor Ω] {k c E : SubField Ω} {N N' M Y Z Q : Ω.Sub Unit} {π φ : Ω.Map Unit Unit} {s δ ε : ℝ} {S : Set Site}

theorem sparse_of_le (h : Sparse E N Y s ε) (l : N' ≤ N) : Sparse E N' Y s ε := fun Z z le => le_trans (by
  have := excess_sup_right_le (N' ⊔ Z) (N' ⊔ Y) N
  rw [excess_of_ge₂ (by order), excess_of_ge₂ (by order), show N' ⊔ Z ⊔ N = N ⊔ Z by order, show N' ⊔ Y ⊔ N = N ⊔ Y by order] at this
  simp only [exc]; linarith) (h Z z le)

theorem Reduced.exc_le_add_of_reduced (h : Reduced k c E N Y s δ M π) : exc N Y ≤ exc M Y + δ := by
  obtain ⟨J, -, l, e⟩ := h.relations
  grw [l, excess_sup_le₂, e]

theorem Reduced.exists_spread (h : Reduced k c E N Y s δ M π) (n : Normal c M Y Z Q φ) (le : k ≤ c) (p : 0 < s) (ne : Q ≠ ⊥) (o : On Sᶜ Q)
    (e : δ ≤ ε * rk Q) : ∃ d : Spread k S ∅ ε, c d.Q ∧ c d.map.graph ∧ d.Dense k ⊤ ∧ d.Dense E Z := by
  replace h := h.mono e
  have r := rk_inf_preimage n.rk_eq n.image
  have zero {X Y'} (l : M ⊓ X ≤ π.preimage Y') : exc (φ.preimage X ⊓ Q) ((π.comp φ).preimage Y') = 0 := by
    rwa [excess_eq_zero₂, Lin.Map.preimage_comp, ← Lin.Map.image_le_iff, inf_comm, φ.image_inf_preimage, n.image]
  refine ⟨⟨Q, π.comp φ, s, ne, p, by simpa using o, by simp, fun z => by simpa only [Lin.Map.preimage_comp, r] using h.sparse z⟩, n.const,
    Class.HasMap.comp (le h.map) n.map, h.source.imp fun X ⟨x, l, b⟩ => ⟨x, ?_⟩, h.kernel.imp fun X ⟨x, l, b⟩ => ⟨x, ?_⟩⟩ <;> dsimp only
  · rw [← φ.preimage_top, zero (inf_le_left.trans l)]; simpa [add_mul, n.rk_eq] using b
  · rwa [add_mul, ← n.indep.rk_inf, n.kernel, zero l, mul_zero, zero_add, inf_comm, r]

end Flat

namespace Base.Over

variable {G : HaarGroup} {A : Base G} (F : A.Over) {T : Frame A.Ω G A.P} {ψ : Profile G} {N R B : F.Ω.Sub Unit}

def Shares : Prop := ∀ {N R B : F.Ω.Sub Unit} {s ε Λ : ℝ}, Sparse F.fns N B s ε → 0 ≤ s → F.v.const N → F.consts R → F.fns B → N ≤ R → 0 ≤ Λ →
  rawHull F.v.const Λ N B ≤ s * rawHull F.consts Λ R B + ε * Λ

end Base.Over

namespace Flat

variable {G : HaarGroup} {A : Base G} (F : A.Over) {T : Frame A.Ω G A.P} {ψ : Profile G} {N R B : F.Ω.Sub Unit}

theorem consts_le_const : F.consts ≤ F.v.const := by rintro _ _ _ ⟨X, -, rfl⟩; exact F.const_eq.ge ⟨_, trivial, rfl⟩
theorem consts_le_functions : F.consts ≤ F.fns := by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨A.const X, A.v.tower.const_le (A.const_eq.ge ⟨_, trivial, rfl⟩), F.incl.fn_const X⟩
theorem functions_le_field : F.fns ≤ F.v.field := PartialFieldEmb.range_le _ |>.2 fun _ _ _ => F.incl.fn.field

variable {F} (m : T ∈ A.v.frames) (f : F.S.Fits (F.ground.frame T) ψ)
include m f

theorem functions_jets (b : F.fns B) (o : On T.sitesᶜ B) : F.fns (F.v.jets (F.ground.frame T) ψ B) := by
  refine ⟨A.v.jets T ψ (F.incl.fn.emb.symm B), ?_⟩
  have d : A.v.dom T (F.incl.fn.emb.symm B) := ⟨PartialFieldEmb.symm_mem _ b, F.incl.fn.emb.symm.on b o⟩
  have e : A.S.Fits T ψ := ⟨A.v.subset m, F.nhd_eq ▸ f.small, by simpa [F.bound_eq, F.ground.width_eq m] using f.wide⟩
  have := A.v.hom_jets m e F.ground (σ := F.incl.fn.emb) (fun c => by
    obtain ⟨X, -, rfl⟩ := A.const_eq.le c; exact (F.incl.fn_const X).trans (F.ground_const X).symm)
    (fun T m ψ => by simpa using! F.incl.fn_K m ψ) (by simpa) d
  exact ⟨A.v.field_jets m e d, by simpa [PartialFieldEmb.apply_symm_apply _ b] using! this⟩

theorem exists_reduced_jets (h : F.Shares) (n : F.v.const N) (r : F.consts R) (b : F.fns B) (le : N ≤ R) (oN : On T.sitesᶜ N) (oR : On T.sitesᶜ R)
    (oB : On T.sitesᶜ B) (pos : 0 < exc N B) {ε C u : ℝ} (e : 0 < ε) (c : 0 < C) (p : 0 < u) (sp : Sparse F.fns N B (exc N B / exc R B) (ε * exc N B))
    (few : ∀ᶠ α in thin G, (sys R B * F.v.pad (F.ground.frame T) α).hull F.consts (2 * (C * (u / α.area))) ≤
      (sys N B * F.v.pad (F.ground.frame T) α).hull F.v.const (C * (u / α.area)) + ε * (u / α.area)) : letI L := F.ground.frame T
    ∃ M π, Reduced F.consts F.v.const F.fns (N ⊓ L.space) (F.v.jets L ψ B) (exc N B / exc R B)
      ((2 * (ψ.area / u / C) + 5) * ((2 * C + 1) * (L.unit * u) * ε * exc N B)) M π ∧ rk M ≤ 2 * C * (L.unit * u) * exc N B := by
  have y := functions_jets m f b oB
  have ks : F.consts (F.ground.frame T).space := by
    obtain ⟨X, -, x⟩ := A.const_eq.le (A.v.const_space m)
    exact ⟨X, trivial, by rw [← F.ground.map_space m, ← x]; exact (F.ground_const X).symm⟩
  have kK (α) : F.fns ((F.ground.frame T).K F.v.pt α) := ⟨_, A.v.field_K m α, F.incl.fn_K m α⟩
  have mem := F.ground.mem m
  rw [← F.ground.sites_eq m] at oN oR oB
  generalize F.ground.frame T = L at *
  have pR : 0 < exc R B := pos.trans_le (by gcongr)
  have pL := L.unit_pos
  have kc := consts_le_const F; have ke := consts_le_functions F; have dom : F.v.dom L B := ⟨functions_le_field F b, oB⟩
  have thick := F.v.excess_jets_le_excess_mark (U := ⊥) mem f F.v.tower.small (by simp) (F.v.fieldAt_bot.ge dom.1) oB
    (ε := (2 * C + 1) * (L.unit * u) * ε * exc N B / (1 + exc N B / exc R B)) (by positivity)
  rw [← Level.thin_bot] at few
  obtain ⟨α, few, thick, fit, ne⟩ := (few.and (thick.and ((F.S.level_fits F.v.tower.small f.mem).and (Level.thin_ne_zero _)))).exists
  have pa := Divisor.area_pos.2 ne
  have os : On L.sitesᶜᶜ L.space := by simpa using L.on_space
  have ok : On L.sitesᶜᶜ (L.K F.v.pt α) := by simpa using L.on_K ..
  simp only [Surface.Var.pad, sys_mul oN oB os ok, sys_mul oR oB os ok, Sys.hull_sys, excess_inf_sup_of_on_compl₂ oN oB os ok, excess_inf_sup_of_on_compl₂ oR oB os ok,
    F.S.exc_K fit] at few
  have sp : Sparse F.fns (N ⊓ L.space) (B ⊔ L.K F.v.pt α) (exc N B / exc R B) (ε * exc N B * (L.unit * α.area)) := by
    obtain ⟨S, s, o, o'⟩ := Sys.exists_sites N B
    rw [← F.S.exc_K fit F.v.pt]
    exact sp.mul (S := S ∩ L.sitesᶜ) (by positivity) (A.v.rich_field.range _) (ke ks) (kK α) (s.mono (by simp)) (On.inter o oN) (On.inter o' oB)
      (by sites) (by sites)
  refine (exists_reduced (B := B ⊔ L.K F.v.pt α) (Λ := C * (u / α.area)) (SitedFieldEmbedding.rich_range _) F.v.rich kc ke (F.v.const.inf n (kc ks))
    (F.consts.inf r ks) y (inf_le_inf_right _ le) (by positivity) (by positivity) (by have := ψ.area_nonneg; positivity) (by positivity)
    (fun Z z _ Λ l => ?_) ?_ (fun J j l => ?_) ?_).imp fun M => .imp fun π => .imp_right fun l => l.trans_eq ?_
  · grw [h (sparse_of_le sp inf_le_left) (by positivity) (F.v.const.inf (F.v.const.inf n (kc ks)) (kc z)) z (F.fns.sup b (kK α)) inf_le_right l.1]
    gcongr 1; grw [l.2]; field_simp; linarith
  · field_simp at few ⊢; nlinarith [show 0 < C * L.unit * u * ε * exc N B * exc R B by positivity]
  · have le : J ≤ L.space := l.trans inf_le_right
    have : exc J (L.mark F.v.pt α B) = exc J (B ⊔ L.K F.v.pt α) := by
      simp only [Frame.mark, Cut.pow_unit, ← sup_inf_assoc_of_le _ (L.K_le ..), excess_eq_rank_sub_rank_inf₂]; congr 2; order
    grw [thick F.v (.refl _) rfl J j (by simpa [Cut.pow_unit] using le), this]
    gcongr 1; field_simp; rfl
  · have a := F.v.excess_inf_space_jets₂ mem f dom n oN; have b := F.v.excess_inf_space_jets₂ mem f dom (kc r) oR
    rw [Cut.pow_unit] at a b
    rw [a, b]; field_simp
  · rw [excess_inf_sup_of_on_compl₂ oN oB os ok, F.S.exc_K fit]; field_simp

end Flat

end SteinbergRankThree.Descent
