import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.CurveLowering
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Height

noncomputable section
namespace SteinbergRankThree.Descent.Steps
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid RankTwoForms.Hybrid.Multi
variable {K F : RankTwoForms.Ground} {e : K.Hom F} {A₀ A P : Multi} {base : A₀.Hom A} {high : ∀ j, F.Hom (A.ground j)} {n i j : ℕ} {D : F.S.Prim} {α lam : F.S.SystemClass₂}

variable (e base high j) in
structure Stair where
  P : Multi
  low : A₀.Hom P
  up : P.Hom A
  up_low : up.comp low = base
  mid (i : ℕ) : i < j + 1 → F.Hom (P.ground i)
  up_mid (i h : _) : up.emb.comp (mid i h).emb = (high i).emb
  view : RankTwoForms.Hybrid.View e low (mid j j.lt_add_one)
  old (i : ℕ) : i < j → F.Hom ((A₀.map view.σ₀).ground i)
  upowCompEmbEq (i h : _) : (e.emb.upow view.𝒰).comp (old i h).emb = view.σ.comp (mid i (Nat.lt_add_right 1 h)).emb

def place (m : ∀ i < j, F.Hom (P.ground i)) (i : ℕ) (α : F.S.SystemClass₂) : (P.S i).SystemClass₂ := if h : i < j then (m i h).cl α else (α.1, 0)

theorem place_rulings (m : ∀ i < j, F.Hom (P.ground i)) (i) (z : α.2 = 0) : place m i α = (α.1, 0) := by
  unfold place; split_ifs; exacts [Prod.ext rfl (by simp [z]), rfl]

theorem allowed_place {v l} (m : ∀ i < l, F.Hom (P.ground i)) (a : Allowed v j i α) (z : l ≤ i → α.2 = 0) : Allowed v j i (place m i α) := by
  unfold place; split_ifs with h
  · exact a.cl _
  obtain ⟨d, D⟩ := α
  obtain rfl : D = 0 := z (not_lt.1 h)
  exact ⟨⟨nef_rulings _ a.nef.1.fst_nonneg, by simpa using a.nef.2⟩, by simpa using a.lt, by simpa using a.eq, by simpa using a.gt⟩

theorem cl_rulings (f : P.Hom A) (i a) : f.cl i (a, 0) = (a, 0) := Prod.ext rfl (map_zero (IsChange.prim _))

namespace Stair
variable (s : Stair e base high j)

abbrev N : Multi := A₀.map s.view.σ₀
abbrev Ω : Multi := s.P.map s.view.σ
abbrev toN : A₀.Hom s.N := A₀.toMap _
abbrev far : s.P.Hom s.Ω := s.P.toMap _
abbrev near : s.N.Hom s.Ω := ⟨e.emb.upow s.view.𝒰, fun i => (s.toN.change i).cancel ((s.far.comp s.low).change i) s.view.comm.symm⟩

theorem near_toN : s.near.comp s.toN = s.far.comp s.low := Multi.Hom.ext s.view.comm.symm

theorem up_place (z : j < i → α.2 = 0) : s.up.cl i (place s.mid i α) = (high i).cl α := by
  unfold place; split_ifs with h
  · exact Prod.ext rfl (IsChange.prim_prim _ _ _ (s.up_mid i h) _)
  · rw [cl_rulings]; exact Prod.ext rfl (by simp [z (by omega)])

theorem near_place (z : j ≤ i → α.2 = 0) : s.near.cl i (place s.old i α) = s.far.cl i (place s.mid i α) := by
  obtain h | h := lt_or_ge i j
  · simp only [place, h, Nat.lt_add_right 1 h, dite_true]
    exact Prod.ext rfl ((IsChange.prim_prim _ _ ((s.mid i (by omega)).change.trans (s.far.change i)) (s.upowCompEmbEq i h) _).trans (IsChange.prim_prim _ _ _ rfl _).symm)
  · rw [place_rulings _ _ (z h), place_rulings _ _ (z h), cl_rulings, cl_rulings]

theorem exists_gains (h : Lowering e α) (R : Set Site) (c : R.Countable) (big : R.Infinite) : ∃ δ : Deg (s.far.comp s.low).emb s.toN.emb R,
    δ.Rises (.id _) (.id _) s.near.emb (.id _) ∧ Gains (s.Ω.S j) (s.N.S j) δ (s.far.cl j ((s.mid j j.lt_add_one).cl α)) := by
  obtain ⟨δ, -, h⟩ := h R c big
  let v := s.view
  have fixes {ι : Type} [Finite ι] {Z : (FieldUltrapower v.𝒰 K.k).Sub ι} (z : On Rᶜ Z) : δ.upow v.𝒰 (e.emb.upow v.𝒰 Z) = Z := ((δ.upow _).base z).trans (by simp)
  have low : v.σ₀.comp v.low.emb = udiag v.𝒰 K.k := SitedFieldEmbedding.ext fun _ _ X => (e.emb.upow v.𝒰).eq_iff.1 <|
    (congrArg (· (v.low.emb X)) v.comm).symm.trans ((congrArg (fun f : SitedFieldEmbedding K.k s.P.k => v.σ (f X)) v.low_eq).trans ((congrArg (· (e.emb X)) v.diag).trans (by simp)))
  have far := (s.mid j j.lt_add_one).change.trans (s.far.change j)
  refine ⟨⟨(δ.upow v.𝒰).toPSpec, ⟨(δ.upow _).on, fun {_ _ X} x => (congrArg (δ.upow v.𝒰 <| · X) v.comm).trans (fixes (v.σ₀.on x))⟩, c⟩, fun _ _ Y Z y z => ?_, ?_⟩
  · simpa only [fixes z] using! (δ.upow v.𝒰).le_rk_inf y ((e.emb.upow _).on z)
  refine Gains.comap (f := (s.far.comp s.low).ground j) (f' := s.toN.ground j) (Gains.upow (f := e) (f' := K.id) (δ := δ) h v.𝒰)
    (far.cancel (σ := .id _) (F.diag v.𝒰).change v.diag) ((v.low.change.trans (s.toN.change j)).cancel (σ := .id _) (K.diag v.𝒰).change low) ?_ fun _ _ => rfl
  exact Prod.ext rfl ((congrArg _ (IsChange.prim_prim _ _ far rfl _)).trans (far.prim_prim (σ := .id _) _ _ v.diag _))

include s in
theorem lowers [NeZero n] {β η Λ} (T : RankTwoForms.Hybrid.Tower base (fun j : Fin n => (high j).cl lam) β η Λ) {t : ℝ} (h : Lowering e (1, D)) (small : t ∈ Set.Icc 0 (1 / 4))
    (nef : Nef (1 / 2, t • D)) (l : Nef lam ∧ ‖lam‖ ≤ 2) (m : j ∈ Set.Ioo 0 n) (𝓛) : Lowers T.u 𝓛 (base.upow T.𝒰) (base.upow T.𝒰) (T.at j (1, t • D)) (T.at j (1, 0)) := by
  have zero : Nef ((1 / 2, 0) : F.S.SystemClass₂) := nef_rulings _ fun _ => by simp
  have a₁ := (allowed_self (j := j) nef 1).row l; have a₀ := (allowed_self (j := j) zero 1).row l
  have a := (allowed_self (j := j) zero (1 - t) (by linarith [small.2]) (by linarith [small.1])).row l
  have gt {α i} (h : j < i) : (row lam α j i).2 = 0 := by simp [row, h.not_gt, h.ne']
  have ge {a i} (h : j ≤ i) : (row lam (a, 0) j i).2 = 0 := by simp only [row, h.not_gt, ite_false]; split_ifs <;> rfl
  have cA {α} (a : ∀ i, Allowed (dot lam lam) j i (row lam α j i)) := T.mem_curves base m fun i => (a i).cl (high i).change
  have cP {α} (a : ∀ i, Allowed (dot lam lam) j i (row lam α j i)) := T.mem_curves s.low m fun i => allowed_place s.mid (a i) gt
  have cN {d} (a : ∀ i, Allowed (dot lam lam) j i (row lam (d, 0) j i)) := T.mem_curves s.toN m fun i => allowed_place s.old (a i) ge
  have cΩ := T.mem_curves (s.far.comp s.low) m fun i => (allowed_place s.mid (a₁ i) gt).cl (s.far.change i)
  refine (lowers_shadow T.toLinks 𝓛 (Multi.id _) s.up s.up_low.symm (cA a₁) (cP a₁) fun i => (id_cl ..).trans (s.up_place gt).symm).trans T.top <|
    (lowers_shadow T.toLinks 𝓛 s.far (Multi.id _) rfl (cP a₁) cΩ fun i => (id_cl ..).symm).trans T.top <| .trans T.top ?_ <|
    (lowers_shadow T.toLinks 𝓛 s.near s.far s.near_toN (cN a₀) (cP a₀) fun i => s.near_place ge).trans T.top <|
    lowers_shadow T.toLinks 𝓛 s.up (Multi.id _) s.up_low (cP a₀) (cA a₀) fun i => (s.up_place gt).trans (id_cl ..).symm
  refine (lowers_gain T.toLinks (α₁ := fun i => s.far.cl i (place s.mid i (row lam (1, t • D) j i))) 𝓛 s.near ⟨j, m.2⟩ _ (cN a) small.1 (s.exists_gains h)
    (fun i ne => ?_) ?_ ?_).mono fun _ _ => by rw [s.near_toN]; exact le_rfl
  · rw [s.near_place ge]; simp only [row, Fin.val_ne_of_ne ne, ite_false, and_self]
  · rw [s.near_place ge, ← map_smul, ← map_add]
    simp only [row, place, lt_irrefl, ite_true, ite_false, Nat.lt_add_one, dite_true]
    refine congrArg _ (.trans (congrArg _ ?_) ((map_add ..).trans (congrArg _ (map_smul ..))))
    ext <;> simp
  · rw [place_rulings _ _ (ge le_rfl), place_rulings _ _ (ge le_rfl)]; ext <;> simp [row]

end Stair
end SteinbergRankThree.Descent.Steps
