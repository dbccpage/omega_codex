import Gln.GaussianModel.Foundations.Moduli.Regular.Tame

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Sheaf Filter Topology Set Rules MeasureTheory GaussianFoundations.Flow

variable {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

section
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {Φ : L.Sub (ι ⊕ Unit)} {Ψ : L.Sub (κ ⊕ Unit)} {X Y : L.Sub (ι × κ)}

def packTwo (Φ : L.Sub (ι ⊕ Unit)) (Ψ : L.Sub (κ ⊕ Unit)) (X : L.Sub (ι × κ)) : L.Sub Unit := pack Φ (pack (packAlong ι Ψ) X)

structure TwoPackings (S : Set Site) (Φ : L.Sub (ι ⊕ Unit)) (Ψ : L.Sub (κ ⊕ Unit)) : Prop where
  fst : IsPacking Φ
  snd : IsPacking Ψ
  on_fst : On Sᶜ Φ
  on_snd : On Sᶜ Ψ
  indep : Indep Φ Ψ

namespace TwoPackings
variable (h : TwoPackings S Φ Ψ)
include h

theorem symm : TwoPackings S Ψ Φ := ⟨h.2, h.1, h.4, h.3, h.5.symm⟩

theorem indep_half (o : On S X) : Indep (pack (packAlong ι Ψ) X) Φ :=
  Class.pack (GaussianFoundations.Apart Φ) (Class.packAlong _ h.indep.symm.apart) (On.indep_compl o h.on_fst)

theorem map_top : packTwo Φ Ψ ⊤ = ⊤ := by rw [packTwo, (h.snd.along ι).pack_top, h.fst.packs.pack_top]
theorem map_bot : packTwo Φ Ψ ⊥ = ⊥ := by rw [packTwo, (h.snd.along ι).pack_bot, h.fst.packs.pack_bot]

theorem map_inf (X Y) : packTwo Φ Ψ (X ⊓ Y) = packTwo Φ Ψ X ⊓ packTwo Φ Ψ Y := by
  simp only [packTwo, (h.snd.along ι).pack_inf, h.fst.packs.pack_inf]

theorem map_sup (o : On S X) (o' : On S Y) : packTwo Φ Ψ (X ⊔ Y) = packTwo Φ Ψ X ⊔ packTwo Φ Ψ Y := by
  rw [packTwo, (h.snd.along ι).pack_sup (On.indep_compl o h.on_snd).base (On.indep_compl o' h.on_snd).base,
    h.fst.packs.pack_sup (h.indep_half o).base (h.indep_half o').base]; rfl

theorem rk_eq (o : On S X) : Nat.card ι * Nat.card κ * rk (packTwo Φ Ψ X) = rk X := by
  have := h.fst.nonempty; have := h.snd.nonempty
  have := Nat.card_pos (α := ι); have := Nat.card_pos (α := κ)
  rw [packTwo, h.fst.rk_pack (h.indep_half o), h.snd.rk_packAlong (On.indep_compl o h.on_snd)]; field_simp

theorem card_mul_exc_packTwo (o : On S X) (o' : On S Y) : Nat.card ι * Nat.card κ * exc (packTwo Φ Ψ X) (packTwo Φ Ψ Y) = exc X Y := by
  rw [exc, ← h.map_sup o o', mul_sub, h.rk_eq o', h.rk_eq (Class.sup _ o o'), exc]

theorem le_iff (o : On S X) (o' : On S Y) : packTwo Φ Ψ X ≤ packTwo Φ Ψ Y ↔ X ≤ Y :=
  ⟨fun l => excess_eq_zero₂.1 (by rw [← h.card_mul_exc_packTwo o o', excess_eq_zero₂.2 l, mul_zero]), fun l => pack_mono (pack_mono l)⟩

theorem map_left {X : L.Sub ι} (o : On S X) : packTwo Φ Ψ (X.left κ) = pack Φ X := by rw [packTwo, h.snd.pack_left (On.indep_compl o h.on_snd)]

theorem map_right {X : L.Sub κ} (o : On S X) : packTwo Φ Ψ (X.right ι) = pack Ψ X := by
  rw [packTwo, h.snd.pack_right, h.fst.packs.pack_pow (Indep.symm (Class.pack (GaussianFoundations.Apart Φ) h.indep.symm (On.indep_compl o h.on_fst))), pow_unit]

theorem comm (X : L.Sub (κ × ι)) : packTwo Φ Ψ (X.reindex (.prodComm κ ι)) = packTwo Ψ Φ X := by
  ext y
  have e : ((Φ.tens Ψ).map (Mat.snd.right _)).map (Mat.snd.left _) = ⊤ := by
    have := h.indep
    rw [← tens_map this, ← map_tens (by indep), h.fst.target, h.snd.target]; simp
  obtain ⟨_, ⟨a, m, rfl⟩, e⟩ := e.ge (mem_top (x := fun _ => y ()))
  obtain rfl : (fun _ => a (.inr (), .inr ())) = y := funext fun _ => by simpa using congrFun e ((), ())
  have split {α : Type} (f : α ⊕ Unit → L.M) : Sum.elim (fun i => f (.inl i)) (fun _ => f (.inr ())) = f := by ext (_ | _) <;> rfl
  have p k := (congrArg (· ∈ Φ) (split _)).mpr ((mem_tens.1 m).1 k)
  have q i := (congrArg (· ∈ Ψ) (split _)).mpr ((mem_tens.1 m).2 i)
  rw [packTwo, packTwo, h.fst.packs.mem_pack_iff (p (.inr ())), h.snd.packs.mem_pack_iff (q (.inr ())),
    (h.snd.along ι).mem_pack_iff (x := fun s => a (.inl s.1, .inl s.2)) (mem_packAlong.2 fun i => q (.inl i)),
    (h.fst.along κ).mem_pack_iff (x := fun s => a (.inl s.2, .inl s.1)) (mem_packAlong.2 fun k => p (.inl k))]
  simp

variable {C P : Class L} (x : PPoint C P Ω) (m : C Φ) (m' : C Ψ)
include m m'

theorem point : TwoPackings S (x Φ) (x Ψ) :=
  ⟨x.isPacking m h.1, x.isPacking m' h.2, x.on (x.le m) h.3, x.on (x.le m') h.4, x.indep (x.le m) (x.le m') h.5⟩

theorem map_point (a : P X) (o : On S X) : packTwo (x Φ) (x Ψ) (x X) = x (packTwo Φ Ψ X) := by
  have b : P (pack (packAlong ι Ψ) X) := P.pack (P.packAlong (x.le m')) a
  rw [packTwo, packTwo, x.map_pack m h.fst b (h.indep_half o)]; congr 1
  have k := (x.isPacking m' h.snd).along ι
  have i := On.indep_compl o h.on_snd
  have n := C.packAlong (κ := ι) m'
  have n' := x.le n
  have base : C (packBase Ψ) := C.packBase m'
  have r := (x.isPacking m' h.snd).rk_packAlong (x.indep a (x.le m') i)
  rw [x.rk_eq a, ← h.snd.rk_packAlong i, ← x.rk_eq b] at r
  set G := packAlong ι Ψ ⊓ X.comap .fst
  have g : P G := by unfold G; in_class
  have l : x G ≤ packAlong ι (x Ψ) := (x.mono g n' inf_le_left).trans (x.map_packAlong m').le
  have inj {K : Lin} [Ranked K] {Θ H : K.Sub (ι × κ ⊕ ι)} {Q} (p : Packs Θ Q) (l : H ≤ Θ) : rk (H.map .snd) = rk H := rk_map_eq fun z m e => by
    have := (p.zero_iff (x := z ∘ .inl) (y := z ∘ .inr) (by simpa using l m)).2 (by simpa [Function.comp_def] using e)
    ext (i | i); exacts [congrFun this i, by simpa using congrFun e i]
  have s : rk ((x G).map .snd) = rk (x (pack (packAlong ι Ψ) X)) := by
    rw [inj k l, x.rk_eq g, x.rk_eq b, ← inj (h.snd.along ι) inf_le_left]; rfl
  exact (eq_of_le_of_rk_le (map_mono .snd (le_inf l (x.le_comap g a inf_le_right))) (r.trans s.symm).le).symm.trans
    (eq_of_le_of_rk_le (x.map_le .snd g) s.ge)

end TwoPackings
end

namespace SmoothCurve
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] (c : SmoothCurve L) {g : Equiv.Perm Site} {k k' : ℕ} {φ ψ : line → ℝ}

theorem packTwo_Γ (f : Frame c.toCurve) {B : L.Sub ι} {Ψ} (r : c.Reg B) (b : Bdl B) (o : On f.sitesᶜ B) (p : IsPacking Ψ) (m : c.C Ψ)
    (o' : On f.sitesᶜ Ψ) (i : Indep B Ψ) : packTwo f.Φ Ψ (c.σ.Γ f.k (sheaf B)) = f.Γ (pack Ψ B) := by
  have good : f.Good (pack Ψ B) := Class.pack _ ⟨⟨Constants.regular_const m, o'⟩, c.C.bundle_of_constant m⟩ ⟨⟨r, o⟩, b⟩
  replace o := On.mono o f.sub_σ; replace o' := On.mono o' f.sub_σ
  rw [f.Γ_eq good le_rfl rfl]
  refine congrArg (pack f.Φ) (eq_of_le_of_rk_le (Fibres.sec_pack_le ⟨r, b, o⟩ p m o') ?_).symm
  have ⟨T, t, t'⟩ := i
  rw [p.rk_packAlong ⟨_, c.σ.on_Γ (lies_sheaf t), compl_union .. ▸ On.inter o' t'⟩, Fibres.sec, rk_reindex, c.σ.rk_Γ (c.σ.dom_sheaf r o),
    c.σ.rk_Γ (f.dom (f.dom_sheaf good)), H0_bot_sheaf b, H0_bot_sheaf good.2, ← p.h0_pack (c.C.neutral m) (isSubbundlePair_bot b) _ (by simp) i, p.packs.pack_bot]

structure Unpacks (g : Equiv.Perm Site) (F G : Rules.Factor c.square) (Φ : L.Sub (Fin k ⊕ Unit)) (Ψ : L.Sub (Fin k' ⊕ Unit)) : Prop
    extends c.TwoLegs F G k k', TwoPackings (c.σ.sites ∪ g '' c.σ.sites) Φ Ψ where
  const_fst : c.C Φ
  const_snd : c.C Ψ
  width_fst : F.width = k
  width_snd : G.width = k'
  sites_fst : c.σ.sites ⊆ F.sites ∧ On F.sites Φ
  sites_snd : g '' c.σ.sites ⊆ G.sites ∧ On G.sites Ψ
  K_fst (φ : line → ℝ) : pack Φ (c.K k φ) = F.K φ
  K_snd (φ : line → ℝ) : pack Ψ (perm g (c.K k' φ)) = G.K φ
  T_fst (w) : pack Φ (c.σ.T k w) = F.T w
  T_snd (w) : pack Ψ (perm g (c.σ.T k' w)) = G.T w
  Γ_fst {ψ : line → ℝ} : c.square.Fin ψ → packTwo Φ Ψ (c.σ.Γ k (sheaf (perm g (c.K k' ψ)))) = F.Γ (G.K ψ)
  Γ_snd {ψ : line → ℝ} : c.square.Fin ψ → packTwo Ψ Φ ((c.σ.copy g).Γ k' (sheaf (c.K k ψ))) = G.Γ (F.K ψ)

theorem exists_unpacks (d : Disjoint (g '' c.σ.sites) c.σ.sites) (p : 0 < k) (p' : 0 < k') :
    ∃ (F G : _) (Φ : L.Sub (Fin k ⊕ Unit)) (Ψ : L.Sub (Fin k' ⊕ Unit)), c.Unpacks g F G Φ Ψ := by
  obtain ⟨f, rfl, e⟩ := exists_frame c.toCurve p (c.σ.countable.image g)
  obtain ⟨f', rfl, e'⟩ := exists_frame c.toCurve p' (f.factor.countable.preimage g.injective)
  have dis : Disjoint f.sites (g '' f'.sites) := by
    rw [Frame.sites.eq_1 f', image_union]; exact (d.symm.union_left e).union_right (disjoint_image_right.2 e'.symm)
  have s : c.σ.sites ⊆ f.sites := subset_union_left
  have s' : g '' c.σ.sites ⊆ g '' f'.sites := image_mono subset_union_left
  have o : On f.sites f.Φ := On.inr f.on
  have o' : On (g '' f'.sites) (perm g f'.Φ) := On.image (On.inr f'.on) g
  refine ⟨f.factor, f'.factor.copy g, f.Φ, perm g f'.Φ, ⟨c.isLeg_factor f, (c.isLeg_factor f').copy g, dis, le_rfl, le_rfl⟩,
    ⟨f.packing, f'.packing.perm g, On.compl f.on (f.disjoint.union_right e).symm, On.compl (On.image f'.on g)
      ((dis.mono s (image_mono subset_union_right)).union_left ((disjoint_image_iff g.injective).2 f'.disjoint.symm)), On.indep o o' dis⟩,
    f.const, c.C.perm g f'.const, rfl, rfl, ⟨s, o⟩, ⟨s', o'⟩, fun _ => rfl, fun _ => (Hom.map_pack _).symm, fun _ => rfl,
    fun _ => (Hom.map_pack _).symm, fun {ψ} h => ?_, fun {ψ} h => ?_⟩
  · have oK := On.mono (On.image (c.on_K f'.k ψ) g) s'
    rw [c.packTwo_Γ f (c.reg_of_alg (by simp)) (Invariant.bdl_perm g (c.finiteHeight_K_of_fin h _)) (On.compl oK dis) (f'.packing.perm g)
      (c.C.perm g f'.const) (On.compl o' dis) ((f'.indep (f'.off (c.on_K _ _))).perm g), ← Hom.map_pack]; rfl
  · have back {ι : Type} [Finite ι] {X : L.Sub ι} (o : On f.sites X) : On f'.sitesᶜ (perm g⁻¹ X) :=
      (on_image_perm (g := g)).1 (by simpa [image_compl_eq g.bijective] using On.compl o dis.symm)
    have := c.packTwo_Γ f' (c.reg_of_alg (by simp)) (Invariant.bdl_perm g⁻¹ (c.finiteHeight_K_of_fin h f.k)) (back (On.mono (c.on_K _ _) s))
      (f.packing.perm g⁻¹) (c.C.perm _ f.const) (back o) ((f.indep (f.off (c.on_K _ _))).perm _)
    rw [← Hom.map_pack] at this
    refine .trans ?_ (congrArg (perm g ·) this)
    simp [packTwo, Sections.copy_Γ]

theorem on_diagonal (g : Equiv.Perm Site) (k k' ψ) : On (c.σ.sites ∪ g '' c.σ.sites) (c.σ.Γ k (sheaf (perm g (c.K k' ψ)))) :=
  c.σ.on_Γ (lies_sheaf (On.image (c.on_K _ _) g))

theorem diagonal_symm (d : Disjoint (g '' c.σ.sites) c.σ.sites) (h : c.square.Fin ψ) (k k') :
    c.σ.Γ k (sheaf (perm g (c.K k' ψ))) = ((c.σ.copy g).Γ k' (sheaf (c.K k (line.adj ψ)))).reindex (.prodComm _ _) := by
  obtain e | ⟨i, j⟩ := isEmpty_or_nonempty (Fin k × Fin k')
  · ext x; obtain rfl : x = 0 := Subsingleton.elim ..; exact iff_of_true (zero_mem _) (zero_mem _)
  obtain ⟨F, G, Φ, Ψ, u⟩ := c.exists_unpacks d i.pos j.pos
  have o := c.on_diagonal g k k' ψ
  have o' := Class.reindex _ (e := .prodComm _ _) (union_comm .. ▸ (c.σ.copy g).on_Γ (k := k') (lies_sheaf (c.on_K k (line.adj ψ))))
  have e := Factor.symm u.disjoint.symm h.1
  rw [← u.Γ_fst h, ← u.Γ_snd h.adj, ← u.comm] at e
  exact ((u.le_iff o o').1 e.le).antisymm ((u.le_iff o' o).1 e.ge)

theorem continuous_K_add_shift (F : Rules.Factor c.square) (p : IsProfile φ) (q : IsProfile ψ) : Continuous fun ξ => F.K (φ + line.shift ξ ψ) := by
  obtain ⟨k, l⟩ := exists_nat_ge (mass ψ + mass ψ)
  refine Metric.continuous_iff.2 fun z ε hε =>
    (Metric.continuous_iff.1 (c.continuous_tr (c.K k ψ)) z _ (mul_pos F.width_pos hε)).imp fun δ h => ⟨h.1, fun u d => ?_⟩
  refine lt_of_mul_lt_mul_left ((F.dist_K_le (p.add (q.shift u)) (p.add (q.shift z))).trans_lt (lt_of_eq_of_lt ?_ (h.2 u d))) F.width_pos.le
  rw [← c.K_shift q, ← c.K_shift q, Curve.K, Curve.K, Curve.Div.dist_K _ _ ((Curve.Div.mass_sup_le ..).trans
    (by simpa [c.mass_graph (q.shift _), mass] using l)), c.dist_graph (q.shift _) (q.shift _)]
  simp [dist₁]

theorem IsRegular.eventually_leading [Regularity c] {x : c.Valued Ω} (r : c.IsRegular x) (d : Disjoint (g '' c.σ.sites) c.σ.sites) {β χ}
    (h : c.square.Fin ψ) (p : IsProfile φ) (b : IsProfile β) (q : IsProfile χ) (l : ∀ θ, β θ ≠ 0 → φ + line.shift θ (line.adj ψ) ≤ χ)
    (m : mass ψ + mass β < k') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ C : Ω.Sub (Fin k), On c.σ.sites C → mass β * exc (x (c.K k χ)) C - ε ≤
      exc (x (c.σ.Γ k (sheaf (perm g (c.K k' ψ)))) ⊓ (x (c.K k φ)).left _) (C.left _ ⊔ (x (perm g (c.K k' β))).right _) := by
  obtain ⟨w, H⟩ := c.leading_one h.adj p .zero b b.1 (w₀ := k') (by simpa) hε
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop w] with k pos big C o
  obtain ⟨F, G, Φ, Ψ, u⟩ := c.exists_unpacks d pos (Nat.cast_pos.1 ((add_nonneg (mass_nonneg h.profile) (mass_nonneg b)).trans_lt m))
  have t := u.point x u.const_fst u.const_snd
  specialize H (C := pack (x Φ) C) r u.toTwoLegs le_rfl (le_max_of_le_left big)
    (On.compl (Class.pack _ (x.on (x.le u.const_fst) u.sites_fst.2) (On.mono o u.sites_fst.1)) u.disjoint.symm)
  have a := c.alg_of_const (c.σ.const_Γ k (sheaf (perm g (c.K k' ψ))))
  have a' : c.Alg (perm g (c.K k' β)) := by simp
  have o₁ := c.on_diagonal g k k' ψ
  have o₂ : On (c.σ.sites ∪ g '' c.σ.sites) (c.K k φ) := On.inl (c.on_K _ _)
  have o₃ : On (c.σ.sites ∪ g '' c.σ.sites) (perm g (c.K k' β)) := On.inr (On.image (c.on_K _ _) g)
  replace o : On (c.σ.sites ∪ g '' c.σ.sites) C := On.inl o
  have x₁ := x.on a o₁; have x₂ := x.on (c.alg_K _ _) o₂; have x₃ := x.on a' o₃
  rw [← t.card_mul_exc_packTwo (by in_class) (by in_class), t.map_inf, t.map_sup (by in_class) (by in_class), t.map_left o, t.map_left x₂, t.map_right x₃,
    u.map_point x u.const_fst u.const_snd a o₁, u.Γ_fst h, ← x.map_pack u.const_fst u.fst (c.alg_K _ _) (On.indep_compl o₂ u.on_fst),
    ← x.map_pack u.const_snd u.snd a' (On.indep_compl o₃ u.on_snd), u.K_fst, u.K_snd, Factor.symm u.disjoint.symm h.1]
  rw [← u.width_fst, ← u.width_snd] at H
  simp only [F.T_width, G.T_width, inf_top_eq, G.K_zero, x.map_top, Pi.zero_apply, sub_zero] at H
  simp only [Nat.card_fin, ← u.width_fst, ← u.width_snd]
  refine le_trans (sub_le_sub_right ?_ _) H
  have i := On.indep_compl (On.inl (c.on_K k χ)) u.on_fst
  have e := t.fst.excess_pack_eq_div_card (x.indep (c.alg_K _ _) (x.le u.const_fst) i) (On.indep_compl o t.on_fst)
  rw [← x.map_pack u.const_fst u.fst (c.alg_K _ _) i, u.K_fst, Nat.card_fin, ← u.width_fst] at e
  rw [← div_le_iff₀' F.width_pos, mul_div_assoc, ← e, mass, ← integral_mul_const]
  refine integral_mono (b.2.mul_const _) (by
    simpa only [mul_comm] using b.integrable_mul
      (continuous_excess₃ (x.continuous (fun _ => F.alg_K _) (c.continuous_K_add_shift F p h.profile.adj)) continuous_const)) fun θ => ?_
  obtain z | z := eq_or_ne (β θ) 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_left (excess_mono₃ (x.mono (F.alg_K _) (F.alg_K _) (F.K_anti (p.add (h.profile.adj.shift θ)) q (l θ z))) le_rfl) (b.1 θ)

end SmoothCurve
end GaussianFoundations.Moduli
