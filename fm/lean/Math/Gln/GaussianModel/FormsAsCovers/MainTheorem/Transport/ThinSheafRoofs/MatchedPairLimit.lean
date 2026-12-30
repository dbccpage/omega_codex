import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MonomialCombinations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MatchedPairSubmodules

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Filter Topology
open Tests.Filtration (of_add of_one of_mem exists_of value_of act_of)
open Grand.Limit (Divisors)
open Rate.Seed (dim dim_mono dim_map_le dim_le_add ofReal_dim)
open Model.Over (mul mul_mul)
open scoped Pointwise

section
variable {K β γ : Type} [OpField K] [Fintype γ] {A B : ModuleCat.{0} Kᵐᵒᵖ}

def columns (u : Bool → Bool → (A ⟶ A)) : Submodule Kᵐᵒᵖ (Bool → A) := (LinearMap.pi fun j => ∑ i, (u j i).hom ∘ₗ .proj i).range

def products (V : Submodule Kᵐᵒᵖ (Bool → A)) (π : β → Bool) (w : γ → β → (A ⟶ B)) : Submodule Kᵐᵒᵖ (β → B) := ⨆ k, V.map (.pi fun j => (w k j).hom ∘ₗ .proj (π j))

theorem mapRank_eq (u : Bool → Bool → (A ⟶ A)) (π : β → Bool) (w : γ → β → (A ⟶ B)) :
    mapRank (fun j (i : γ × Bool) => u (π j) i.2 ≫ w i.1 j) = dim (products (columns u) π w) ⊥ := by
  classical
  refine congrArg (dim · ⊥) (le_antisymm ?_ (iSup_le fun k => ?_))
  · rintro _ ⟨v, rfl⟩
    refine Eq.subst (motive := (· ∈ products (columns u) π w)) ?_ (Submodule.sum_mem_iSup fun k => Submodule.mem_map_of_mem (LinearMap.mem_range_self _ (v ⟨k, ·⟩)))
    ext; simp [Fintype.sum_prod_type]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨fun i => if i.1 = k then v i.2 else 0, funext fun j => ?_⟩
    simp [Fintype.sum_prod_type_right, apply_ite]

theorem exists_columns [IsLat K A] (V : Submodule Kᵐᵒᵖ (Bool → A)) {ε : ℝ} (p : 0 < ε) : ∃ u, columns u ≤ V ∧ dim V (columns u) ≤ ε := by
  obtain ⟨y, l⟩ := Rate.exists_near_lift V.subtype .id (ENNReal.ofReal_pos.2 p).ne'
  refine ⟨fun j i => ModuleCat.ofHom (.proj j ∘ₗ V.subtype ∘ₗ y ∘ₗ .single _ (fun _ => A) i), ?_⟩
  rw [show columns _ = (V.subtype ∘ₗ y).range from congrArg _ (LinearMap.pi_ext fun i v => funext fun j => by cases i <;> simp)]
  have le : (V.subtype ∘ₗ y).range ≤ V := by rintro _ ⟨v, rfl⟩; exact (y v).2
  have : dim ⊤ (V.subtype ∘ₗ y).range ≤ dim ⊤ V + ε := ENNReal.toReal_le_of_le_ofReal (add_nonneg (Rate.Seed.dim_nonneg ..) p.le) <| by
    rw [ENNReal.ofReal_add (Rate.Seed.dim_nonneg ..) p.le, ofReal_dim]; exact le_trans (Rk.anti_right (by exact fun v m => ⟨v, (sub_eq_zero.1 m).symm⟩)) (l.trans_eq (by simp))
  rw [dim_eq_sub le_top (Y := V), dim_eq_sub le_top (Y := LinearMap.range _)] at this
  exact ⟨le, by rw [dim_eq_sub le]; linarith⟩

theorem dim_products [IsLat K B] (V : Submodule Kᵐᵒᵖ (Bool → A)) (w : γ → Bool → (A ⟶ B)) (c) :
    dim (products V (fun _ : Unit => c) fun k _ => w k c) ⊥ = dim ((products V id w).map (.proj c)) ⊥ := by
  rw [show products V (fun _ : Unit => c) (fun k _ => w k c) = ((products V id w).map (.proj c)).map (.pi fun _ => .id) by
    simp only [products, Submodule.map_iSup, ← Submodule.map_comp]; rfl, Rate.Seed.dim_map]
  congr 1; ext; simp [funext_iff]

theorem defect_iSup_le [IsLat K A] {ι : Type} {U : Finset ι → Submodule Kᵐᵒᵖ (Bool → A)} (h : Monotone U) {r : ℝ} (l : ∀ s, defect (U s) ≤ r) : defect (⨆ s, U s) ≤ r := by
  classical
  refine ENNReal.toReal_le_of_le_ofReal ((Rate.Seed.dim_nonneg ..).trans (l ∅)) ?_
  rw [h.directed_le.iSup_inf_eq, Rk.iSup_left (Monotone.directed_le fun _ _ l => inf_le_inf_right _ (h l))]
  exact iSup_le fun s => (ofReal_dim ..).ge.trans (ENNReal.ofReal_le_ofReal (l s))

end

variable {P ι : Type} [Divisors P] {d n R J : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {a b b' : Deg H}
  {𝒰 : Ultrafilter ι} (L : Ultra n 𝒰 M M')

theorem lim_id (a) : L.lim a a (fun _ => 𝟙 _) = 𝟙 _ := by
  have := L.scalar (a := a) (b := a) (φ := 0) (by simp)
  simpa [-AddChar.map_zero_eq_one, scalar_zero, mul, of_one] using this

def limEnd (a) : (ι → Module.End Y.Cᵐᵒᵖ (M.obj a)) →+* Module.End Y'.Cᵐᵒᵖ (M'.obj a) :=
  .mk' ⟨⟨fun u => (L.lim a a fun q => ModuleCat.ofHom (u q)).hom, congrArg (·.hom) (lim_id L a)⟩, 
    fun u v => congrArg ModuleCat.Hom.hom (L.comp (a := a) (b := a) (c := a) (fun q => ModuleCat.ofHom (v q)) fun q => ModuleCat.ofHom (u q))⟩
    fun u v => congrArg (·.hom) ((L.lim a a).map_add (fun q => ModuleCat.ofHom (u q)) fun q => ModuleCat.ofHom (v q))

theorem tendsto_products {β γ : Type} [Fintype β] [Fintype γ] (u : ι → Bool → Bool → (M.obj a ⟶ M.obj a)) (π : β → Bool) (w : ι → γ → β → (M.obj a ⟶ M.obj b)) :
    Tendsto (fun q => dim (products (columns (u q)) π (w q)) ⊥) 𝒰 (𝓝 (dim (products (columns fun j i => L.lim a a (u · j i)) π fun k j => L.lim a b (w · k j)) ⊥)) := by
  simpa only [← mapRank_eq, L.comp] using L.rank fun q j (i : γ × Bool) => u q (π j) i.2 ≫ w q i.1 j

theorem tendsto_side {γ : Type} [Fintype γ] [IsLat Y.C (M.obj b)] [IsLat Y'.C (M'.obj b)] (u : ι → Bool → Bool → (M.obj a ⟶ M.obj a)) (w : ι → γ → Bool → (M.obj a ⟶ M.obj b)) (c) :
    Tendsto (fun q => dim ((products (columns (u q)) id (w q)).map (.proj c)) ⊥) 𝒰
      (𝓝 (dim ((products (columns fun j i => L.lim a a (u · j i)) id fun k j => L.lim a b (w · k j)).map (.proj c)) ⊥)) := by
  simpa only [← dim_products] using tendsto_products L u (fun _ : Unit => c) fun q k _ => w q k c

theorem tendsto_defect {γ : Type} [Fintype γ] [IsLat Y.C (M.obj b)] [IsLat Y'.C (M'.obj b)] (u : ι → Bool → Bool → (M.obj a ⟶ M.obj a)) (w : ι → γ → Bool → (M.obj a ⟶ M.obj b)) :
    Tendsto (fun q => defect (products (columns (u q)) id (w q))) 𝒰 (𝓝 (defect (products (columns fun j i => L.lim a a (u · j i)) id fun k j => L.lim a b (w · k j)))) := by
  simpa only [defect_eq] using (tendsto_products L u id w).sub (tendsto_side L u w true)

set_option maxHeartbeats 1000000 in
theorem exists_limit [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y'.C (M'.obj a)] {D S B} (sp : L.Spans D S B) (sub : S ⊆ Y'.all.sec D) (le : D ≤ (b - b').1)
    (same : Model.dim M' a = Model.dim M a) {Φ : Set (X.E n)} (fin : Φ.Finite) {ψ : X.E n} (deg : ∀ φ ∈ Φ, ∀ l ≤ J, ∀ p, X.val n p (φ + l • ψ) ≤ (b' - a).1 p) {η ε r : ℝ}
    (pos : 0 < ε) (h : ∀ᶠ q in 𝒰, ∃ p : Pairs M a R, p.Fills η ∧ defect (p.span (scalar Y ψ) J (combs (B q) * scalar Y '' Φ) b) ≤ r) :
    ∃ p : Pairs M' a R, p.Fills (η + ε) ∧ defect (p.span (scalar Y' ψ) J (S * scalar Y' '' Φ) b) ≤ r := by
  obtain ⟨p, h⟩ := h.choice
  obtain ⟨T, -, eT⟩ := (𝒰.eventually_exists_mem_iff (P := fun T q => (p q).T = T) (Set.finite_Iic fun _ => Finset.Icc 1 R)).1 (.of_forall fun q => ⟨_, (p q).subset, rfl⟩)
  obtain ⟨q₀, rfl⟩ := eT.exists
  choose Λ eΛ using fun c => L.hom fun q => (p q).Λ c
  choose u into near using fun q => exists_columns (p q).V pos
  replace eΛ (c : Bool) (b : Deg H) : ((Λ c).app b).hom = limEnd L b fun q : ι => ModuleCat.Hom.hom (((p q).Λ c).app b) := by rw [eΛ]; rfl
  let p' : Pairs M' a R := ⟨Λ, (p q₀).T, (p q₀).disjoint, (p q₀).subset, fun c b => by
    rw [eΛ]
    suffices ∀ f : ι → Module.End Y.Cᵐᵒᵖ (M.obj b), (∀ᶠ q in 𝒰, f q = 0) → limEnd L b f = 0 from
      (map_roots (limEnd L b) ..).trans (this _ (eT.mono fun q e => by rw [← e, Polynomial.aeval_pi_apply₂, (p q).root]))
    intro f z
    have := tendsto_nhds_unique_of_eventuallyEq (L.rank (a := fun _ => b) (b := fun _ => b) fun q (_ _ : Unit) => ModuleCat.ofHom (f q)) (tendsto_const_nhds (x := 0))
      (z.mono fun q e => by simp [mapRank, e, LinearMap.pi_zero])
    replace this := Model.eq_zero_of_null (f := .id) ((ofReal_dim ..).symm.trans ((congrArg _ this).trans ENNReal.ofReal_zero)) bot_le
    exact LinearMap.ext fun v => by simpa using! congrFun (this ⟨fun _ => v, rfl⟩) (), columns fun j i => L.lim a a (u · j i)⟩
  refine ⟨p', fun c => ?_, ?_⟩
  · have := tendsto_side L u (fun _ (_ : Unit) _ => 𝟙 _) c
    simp only [lim_id, products, iSup_const, ModuleCat.hom_id, LinearMap.id_comp, id, LinearMap.pi_proj, Submodule.map_id] at this
    refine ge_of_tendsto (this.add_const _) (h.mono fun q h => ?_)
    have := dim_le_add ((p q).V.map (.proj c)) ((columns (u q)).map (.proj c)) ⊥
    grw [sup_bot_eq, dim_map_le (Submodule.le_comap_map _ (columns (u q))), near] at this; linarith [h.1 c]
  have := fin.fintype
  let U (s : Finset S) := ⨆ k : s × Φ × Fin (J + 1), p'.V.map (p'.move a b (k.1.1.1 * scalar Y' (k.2.1.1 + k.2.2.1 • ψ)) k.2.2)
  have mono : Monotone U := fun s t l => iSup_le fun k => le_iSup_of_le (⟨k.1, l k.1.2⟩, k.2) le_rfl
  refine (defect_mono (Pairs.span_le.2 ?_)).trans (defect_iSup_le mono fun s => ?_)
  · rintro _ ⟨s, m, _, ⟨φ, k, rfl⟩, rfl⟩ l le v i
    exact Submodule.mem_iSup_of_mem {⟨s, m⟩} (Submodule.mem_iSup_of_mem (⟨⟨s, m⟩, by simp⟩, ⟨φ, k⟩, ⟨l, by omega⟩) ⟨v, i, by simp only [scalar_add, scalar_nsmul, mul_assoc]⟩)
  obtain ⟨t, mem, eq⟩ := sp.out (s := fun k : s => k.1.1) (·.1.2)
  obtain ⟨τ, eq⟩ := eq b' b le
  have sec q k : t q k ∈ Y.all.sec ↑(b - b') := Y.sec_le le <| (AddSubgroup.closure_le _).2
    (by rintro _ ⟨s, m, c, rfl⟩; simpa using Y.all.mul (sp.mem q m) (Y.const_mem_sec c)) (mem q k)
  have small (k : Φ × Fin (J + 1)) := deg _ k.1.2 _ k.2.is_le
  refine le_trans ?_ (le_of_tendsto (tendsto_defect L u fun q (k : s × Φ × Fin (J + 1)) c =>
    mul M a b (t q k.1 * scalar Y (k.2.1.1 + k.2.2.1 • ψ)) ≫ ModuleCat.ofHom ((((p q).Λ c).app b).hom ^ k.2.2.1)) (h.mono fun q h => le_trans (defect_mono ?_) h.2))
  · refine le_trans (dim_mono (fun v m => ?_) le_rfl) (dim_map_le (f := τ.inv.hom.compLeft Bool) bot_le _)
    refine ⟨τ.hom.hom.compLeft Bool v, ⟨?_, (congrArg τ.hom m.2).trans (map_zero _)⟩, by ext; simp⟩
    refine Submodule.mem_comap.1 (SetLike.le_def.1 (iSup_le fun k => ?_) m.1)
    refine Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem k ⟨v, m, funext fun c => ?_⟩))
    have swap {Y : X.Over} {M : Y.Mod H} (p : Pairs M a R) x : M.act a b x ≫ ModuleCat.ofHom (((p.Λ c).app b).hom ^ k.2.2.1) =
      ModuleCat.ofHom (((p.Λ c).app a).hom ^ k.2.2.1) ≫ M.act a b x := by ext; exact (p.act_pow ..).symm
    have pow : L.lim a a (fun q => ModuleCat.ofHom ((((p q).Λ c).app a).hom ^ k.2.2.1)) = ModuleCat.ofHom (((p'.Λ c).app a).hom ^ k.2.2.1) :=
      ModuleCat.hom_ext ((map_pow (limEnd L a) ..).trans (congrArg (· ^ _) (eΛ c a).symm))
    change L.lim a b _ (v c) = ((mul M' a b _ ≫ ModuleCat.ofHom (((p'.Λ c).app b).hom ^ k.2.2.1)) ≫ τ.hom) (v c)
    simp only [mul, swap]
    simp only [← act_of M (scalar_mem Y (small k.2)) (sec ..), ← act_of M' (scalar_mem Y' (small k.2)) (Y'.sec_le le (sub k.1.1.2))]
    erw [L.comp (b := a), L.comp (b := b'), pow, L.scalar (small k.2), ← eq]; simp
  refine iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun v m => ?_
  have := Pairs.mem_span (ξ := scalar Y ψ) (b := b) (Set.mul_mem_mul (mem q k.1) (Set.mem_image_of_mem (scalar Y) k.2.1.2)) k.2.2.is_le (into q m)
  rwa [mul_assoc, ← scalar_nsmul, ← scalar_add] at this

end FormsAsCovers.Summit.Transport.Seeds
