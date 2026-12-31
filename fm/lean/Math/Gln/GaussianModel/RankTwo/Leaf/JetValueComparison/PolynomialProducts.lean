import Gln.GaussianModel.RankTwo.Leaf.Heights.Defs

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F Ω : Lin} [Tensor F] [Tensor Ω] {𝒜 : Line τ F} {m v : ℕ} {x y : Qbar} {a c : ℝ} {ε : ℚ} {Y : F.Sub Unit} {Γ Γ' : F.Sub (Fin v)}

theorem onMap_mulBy {e : SitedFieldEmbedding F Ω} {P : Polys τ Ω} (h : 𝒜.Models e P) (m v x ε) :
    e.toHom.onMap (𝒜.mulBy m v x ε) = P.oper (Fin m) (Fin v) fun i p => (Width.N τ).root x ε i * p :=
  Lin.Map.graph_injective (by rw [← h.mulBy, Hom.map_graph])

@[simp] theorem root_zero (Q : Width τ) (a) : Q.root 0 a = fun i => X ^ Q.len a i := by ext1; simp [Width.root]

theorem oper_incl (P : Polys τ Ω) {T} (h : IsOper Adm T) (l : m ≤ v) {n} (f) :
    P.oper (Fin v) (Fin n) T (P.oper (Fin m) (Fin v) (fun _ p => p) f) = P.oper _ _ T f := by
  rw [P.oper_oper_cut h .id, ← P.oper_congr_cut h (.of_forall fun i p d => ?_)]
  rw [cut_eq_self (p := p) (d.trans_le (by simp only [Nat.card_fin]; gcongr))]

variable (𝒜)

theorem mulBy_pow (h : On 𝒜.sitesᶜ Y) : (𝒜.mulBy m v x ε).image (Y.pow _) ≤ Y.pow _ := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  rw [← e.le_iff, Hom.map_image, onMap_mulBy o, Lax.map_pow, Lax.map_pow, Lin.Map.image_le_iff]
  exact fun _ k => Lin.Map.mem_preimage.2 (P.oper_mem (.mul (.root (.adm _))) (P.stable (o.sites ▸ e.on h)) k)

theorem range_mulBy (p : 0 ≤ ε) (l : (ε : ℝ) ≤ v) : (𝒜.mulBy v v 0 ε).range = 𝒜.zeros v 0 ε := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  have p : (0 : ℝ) ≤ ε := mod_cast p
  have q : IsMonic Adm (.N τ) _ _ := .root (.adm 0) p
  rw [← e.eq_iff, Hom.map_image, onMap_mulBy o, o.zeros, P.kernel_eq (.adm _) p]
  refine le_antisymm (Lin.Map.image_le_iff.2 fun f _ => ?_) ((P.multiples_eq q l (by simp)).trans_le (Lin.Map.image_mono _ (by simp)))
  suffices P.rem _ _ _ = 0 by simpa only [Acts.multiples, P.polys_eq_top (κ := Fin v) (v := v) (by simp), top_inf_eq, Lin.Map.mem_preimage, Lin.Sub.mem_bot] using this
  rw [Acts.rem, P.oper_oper_cut q.rem (.mul q.poly), ← P.oper_congr .zero (.of_forall fun i p => ?_), P.oper_zero]; rfl
  rw [root_zero, cut_cut_eq, min_eq_left (by simpa [Width.len_nat] using (Width.N τ).len_mono l i), self_mul_modByMonic (monic_X_pow _)]

def IsIdeal (Γ : F.Sub (Fin v)) : Prop := ∀ x ε, (𝒜.mulBy v v x ε).image Γ ≤ Γ

theorem isIdeal_zeros (l : a ≤ v) : IsIdeal 𝒜 (𝒜.zeros v 0 a) := fun x ε => by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  rw [← e.le_iff, Hom.map_image, onMap_mulBy o, o.zeros, P.kernel_eq_ker, ← Acts.cut, P.cut_eq, Lin.Map.image_le_iff]
  intro f h
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at h ⊢
  have q : IsOper Adm _ := .mul (.root (Q := .N τ) (t := ε) (.adm x))
  have := P.oper_rem_X_pow (κ' := Fin v) ((IsOper.cut ((Width.N τ).len a)).comp q) ((Width.N τ).len a) f
  rw [h, map_zero] at this
  rw [this, Acts.rem, P.oper_oper_cut (.cut _) q]
  refine P.oper_ext fun i p => ?_
  rw [cut_cut_eq, min_eq_left (by simpa [Width.len_nat] using (Width.N τ).len_mono l i), mul_modByMonic, mul_modByMonic _ (p %ₘ _), mul_modByMonic (Width.root ..)]
  simp [cut_cut_eq]

theorem mulBy_relations (p : 0 ≤ ε) (q : 0 ≤ c) (l : c + ε ≤ v) (s) {A : Qbar → F.Sub Unit} (h : ∀ y, On 𝒜.sitesᶜ (A y)) :
    (𝒜.mulBy v v x ε).image (𝒜.relations v ε s A ⊓ 𝒜.polys v c) ≤ 𝒜.relations v ε s A ⊓ 𝒜.polys v (c + ε) := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  have p : (0 : ℝ) ≤ ε := mod_cast p
  have r : IsMonic Adm (.N τ) _ _ := .root (.adm x) p
  refine le_inf (Finset.le_inf fun y k => le_trans (Lin.Map.image_mono _ (inf_le_inf_right _ (Finset.inf_le k))) ?_) ?_ <;>
    rw [← e.le_iff, Hom.map_image, onMap_mulBy o, Lin.Map.image_le_iff, Hom.map_inf, o.polys]
  · have s := P.stable (o.sites ▸ e.on (h y))
    have := P.polys_inf_preimage (κ := Fin v) (.adm y) p v.cast_nonneg s
    rw [P.polys_eq_top (by simp), top_inf_eq, top_inf_eq] at this
    rw [Hom.map_sup, Lax.map_pow, o.zeros, ← this]
    intro f ⟨h, k⟩
    exact Lin.Map.mem_preimage.2 <| Lin.Map.mem_preimage.2 <| P.jet_mul_mem (.adm y) r.poly r.degLe k q (by simpa) s (Lin.Map.mem_preimage.1 h)
  · exact fun f k => Lin.Map.mem_preimage.2 (o.polys .. ▸ P.mul_mem_polys r.poly r.degLe k.2 q)

theorem cut_incl (l : m ≤ v) : (𝒜.mulBy v m 0 0).comp (𝒜.mulBy m v 0 0) = 1 :=
  have ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  e.onMap_injective <| Lin.Map.ext fun f => by simp [onMap_mulBy o, oper_incl P .id l]

theorem incl_spec (l : m ≤ v) : Function.Injective (𝒜.mulBy m v 0 0) ∧ (𝒜.mulBy m v 0 0).range ≤ 𝒜.polys v m ∧
    ∀ y a, 0 ≤ a → (𝒜.mulBy m v 0 0).image (𝒜.zeros m y a) ≤ 𝒜.zeros v y a := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  refine ⟨Function.LeftInverse.injective (g := 𝒜.mulBy v m 0 0) fun f => by simpa using congr($(cut_incl 𝒜 l) f), ?_, fun y a p => ?_⟩ <;>
    rw [← e.le_iff, Hom.map_image, onMap_mulBy o, Lin.Map.image_le_iff] <;> intro f h
  · simpa [o.polys] using P.oper_mem_of_le (κ' := Fin v) (x := f) .id (by simp) m.cast_nonneg (by simp [P.polys_eq_top])
  have q : IsMonic Adm (.N τ) _ _ := .root (.adm y) p
  have := P.oper_rem (κ' := Fin v) .id q f
  simp [o.zeros, P.kernel_eq (.adm _) p, Acts.multiples, P.polys_eq_top] at h ⊢
  rw [Acts.rem, oper_incl P q.rem l, ← this, h, map_zero]

theorem incl_le {Δ : F.Sub (Fin m)} (l : m ≤ v) (h : (𝒜.mulBy v m 0 0).image Γ ≤ Δ) (r : exc ⊤ (Γ ⊔ 𝒜.zeros v 0 m) ≤ exc ⊤ Δ) :
    (𝒜.mulBy m v 0 0).image Δ ≤ Γ ⊔ 𝒜.zeros v 0 m := by
  obtain ⟨_, _, _, _, e, P, o⟩ := 𝒜.model
  have b : (𝒜.mulBy v m 0 0).image (𝒜.zeros v 0 m) ≤ ⊥ := by
    rw [← e.le_iff, Hom.map_image, onMap_mulBy o, o.zeros, P.kernel_eq_ker, ← Acts.cut, P.cut_eq, Lin.Map.image_le_iff]
    intro f h
    have := P.oper_rem_X_pow (κ' := Fin m) .id ((Width.N τ).len m) f
    rw [mem_bot.1 (Lin.Map.mem_preimage.1 h), map_zero, ← P.oper_congr_cut .id (by simp [cut_cut_eq, Width.len_nat])] at this
    simp [← this]
  have k : Γ ⊔ 𝒜.zeros v 0 m ≤ (𝒜.mulBy v m 0 0).preimage Δ := by rw [← Lin.Map.image_le_iff]; grw [Lin.Map.image_sup, h, b]; simp
  have c : (𝒜.mulBy m v 0 0).preimage ((𝒜.mulBy v m 0 0).preimage Δ) = Δ := by rw [← Lin.Map.preimage_comp, cut_incl 𝒜 l]; simp
  have := (𝒜.mulBy m v 0 0).excess_preimage_le₄ ⊤ ((𝒜.mulBy v m 0 0).preimage Δ)
  rw [c, Lin.Map.preimage_top] at this
  rw [eq_of_le_of_rk_le k (by simp only [excess_of_ge₂ le_top] at this r; linarith), Lin.Map.image_le_iff, c]

variable {𝒜}

theorem IsIdeal.pow (h : On 𝒜.sitesᶜ Y) : IsIdeal 𝒜 (Y.pow (Fin v)) := fun _ _ => mulBy_pow 𝒜 h

theorem IsIdeal.sup (h : IsIdeal 𝒜 Γ) (k : IsIdeal 𝒜 Γ') : IsIdeal 𝒜 (Γ ⊔ Γ') := fun x ε => by grw [Lin.Map.image_sup, h x ε, k x ε]

theorem IsIdeal.inf (h : IsIdeal 𝒜 Γ) (k : IsIdeal 𝒜 Γ') : IsIdeal 𝒜 (Γ ⊓ Γ') := fun x ε =>
  le_inf ((Lin.Map.image_mono _ inf_le_left).trans (h x ε)) ((Lin.Map.image_mono _ inf_le_right).trans (k x ε))

theorem excess_inf_le_corank_of_rk {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {a b u : α} (h : rk (a ⊔ b) + rk u ≤ rk (a ⊓ u ⊔ b ⊓ u) + rk (⊤ : α)) :
    exc (a ⊓ (b ⊔ u)) (a ⊓ b ⊔ u) ≤ exc ⊤ (a ⊔ b ⊔ u) := by
  have c : a ⊓ b ⊔ a ⊓ u ≤ a ⊓ (b ⊔ u) ⊓ (a ⊓ b ⊔ u) := by order
  have d : a ⊓ b ⊓ (a ⊓ u) ≤ a ⊓ u ⊓ (b ⊓ u) := by order
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_top, sup_assoc]
  linarith [rk_mono c, rk_mono d, rk_sup_add_inf (a ⊓ u) (b ⊓ u), rk_sup_add_inf (a ⊓ b) (a ⊓ u), rk_sup_add_inf a b, rk_sup_add_inf b u, rk_sup_add_inf a (b ⊔ u)]

theorem IsIdeal.excess_inf_sup_zeros_le (h : IsIdeal 𝒜 Γ) (k : IsIdeal 𝒜 Γ') (p : 0 ≤ ε) (l : (ε : ℝ) ≤ v) :
    exc (Γ ⊓ (Γ' ⊔ 𝒜.zeros v 0 ε)) (Γ ⊓ Γ' ⊔ 𝒜.zeros v 0 ε) ≤ exc ⊤ (Γ ⊔ Γ' ⊔ 𝒜.zeros v 0 ε) := by
  have main (f : F.Map (Fin v) (Fin v)) (W Z) (a : f.image W ≤ Z) : rk W + rk f.range ≤ rk Z + rk (⊤ : F.Sub (Fin v)) := by
    have := f.excess_image_le₄ ⊤ W
    rw [excess_of_ge₂ le_top] at this; linarith [rk_mono a, rk_le_rk_add_excess f.range (f.image W)]
  rw [← range_mulBy 𝒜 p l]
  refine excess_inf_le_corank_of_rk (main _ _ _ ?_)
  rw [Lin.Map.image_sup]
  exact sup_le_sup (le_inf (h 0 ε) (Lin.Map.image_mono _ le_top)) (le_inf (k 0 ε) (Lin.Map.image_mono _ le_top))

end RankTwoForms.Leaf.JetValueComparison
