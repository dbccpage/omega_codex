import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Affine
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {ι : Type} [Finite ι] {Z : Cover 𝒜 Qbar} {A B : Pt → F.Sub Unit} {b c ξ δ : ℝ} {v d : ℕ}
  {S T : Set Site}

theorem Fits.perm {i X g} {Γ : F.Sub (Fin v × ι)} (h : Z.Fits i ξ Γ X) (e : ∀ s ∈ 𝒜.sites, g s = s) : Z.Fits i ξ (perm g Γ) fun θ a => perm g (X θ a) :=
  Eventually.mono h fun a f => by rw [← (GaussianFoundations.perm g).excess_hom_eq, Z.perm_glue e] at f; simpa using f

theorem exists_away (s : S.Countable) (t : T.Countable) (j : Disjoint S T) (X : ℕ → F.Sub ι) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ ∀ n, On Tᶜ (perm g (X n)) :=
  exists_freshPerm s (eventually_countable_forall.2 fun n => (eventually_on_off S t (X n)).mono fun _ h => On.mono h (Set.union_subset j.subset_compl_right le_rfl))

theorem Fits.exists_off {i X} {Γ : F.Sub (Fin v × ι)} (h : Z.Fits i ξ Γ X) (s : S.Countable) (t : T.Countable) (j : Disjoint (𝒜.sites ∪ S) T) (o : ∀ θ a, On S (X θ a)) :
    ∃ Γ' : F.Sub (Fin v × ι), Z.Fits i ξ Γ' X ∧ On Tᶜ Γ' ∧ exc ⊤ Γ' = exc ⊤ Γ := by
  obtain ⟨g, e, k⟩ := exists_away (𝒜.countable.union s) t j fun _ => Γ
  exact ⟨_, by simpa only [perm_fix (o ..) fun s m => e s (.inr m)] using h.perm fun s m => e s (.inl m), k 0, by simp [corank_eq]⟩

variable (Z) in
def SectionRankLe (A : Pt → F.Sub Unit) (v : ℕ) (ξ c : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ i in grid, ∃ Γ : F.Sub (Fin v × Unit), Z.Fits i (ξ + η) Γ (fun θ a => A (θ, a)) ∧ exc ⊤ Γ ≤ c + η

theorem Sections.sectionRankLe_of_sections (h : Z.Sections b A) (p : 0 < v) : Z.SectionRankLe A v 0 (v * Leaf.corank A + b) := fun η q => (h.out v p η q).mono fun _ => .imp fun _ h =>
  ⟨by simpa using h.1, by have : v * Leaf.rank A ≤ _ := h.2; simp [corank_eq, Leaf.corank]; linarith⟩

theorem SectionRankLe.copy (h : Z.SectionRankLe A v ξ c) [HasLim A] {g} (o : ∀ z, On 𝒜.sitesᶜ (A z)) (o' : ∀ z, On 𝒜.sitesᶜ (perm g (A z))) : Z.SectionRankLe (fun z => perm g (A z)) v ξ c := by
  obtain ⟨u, f, e⟩ := exists_fix 𝒜.countable A o o'
  exact fun η p => (h η p).mono fun _ ⟨Γ, k, r⟩ => ⟨perm u Γ, by simpa only [e] using k.perm f, by simpa [corank_eq] using r⟩

theorem SectionRankLe.mul [Complete F] [IsRich F] (h : Z.SectionRankLe A v ξ c) (k : Z.Sections b B) (v0 : 0 < v) (cS : S.Countable) (cT : T.Countable) (j : Disjoint (𝒜.sites ∪ S) T)
    (oA : ∀ z, On S (A z)) (oB : ∀ z, On T (B z)) : Z.SectionRankLe (fun z => A z ⊔ B z) v (Leaf.corank B * ξ) (Leaf.corank B * c + b) := fun η p => by
  obtain ⟨γ, γ0, hγ⟩ := (eventually_small (2 * v + 3) p).exists
  have ρ : rankOf B ∈ Set.Icc 0 1 := isClosed_Icc.mem_of_tendsto k.tendsto (.of_forall fun _ => ⟨rk_nonneg _, rk_le_one _⟩)
  filter_upwards [h γ γ0, k.out v v0 γ γ0, eventually_fine v0, tendsto_order.eventually (eventually_small 1 γ0)] with ⟨d, ε⟩ ⟨Γ, f, r⟩ ⟨Δ, f', r'⟩ ⟨d0, ε0, εv⟩ ⟨_, hε⟩
  dsimp only at *
  obtain ⟨s, hs, n⟩ := (frequently_cofinite_iff_infinite.1 ((eventually_most.1 (k.tendsto.eventually_le_const (lt_add_of_pos_right _ γ0))).and
    (f'.and (eventually_cofinite_ne 0))).frequently).exists_subset_card_eq ⌊v / ε⌋₊
  have k₁ := (le_div_iff₀ ε0).1 (Nat.floor_le (div_nonneg v.cast_nonneg ε0.le))
  have k₂ := (div_lt_iff₀ ε0).1 (Nat.lt_floor_add_one (v / ε))
  rw [← n] at k₁ k₂
  obtain ⟨C, oC, rC, gen⟩ : ∃ C : F.Sub Unit, On (𝒜.sites ∪ S)ᶜ C ∧ rk C = 1 - rankOf B ∧ ∀ a ∈ s, ∀ r ∈ range d, rk (B ((Angle.node d r), a) ⊓ C) ≤ γ := by
    obtain ⟨C, -, -, rC, gen⟩ := (rich_top (Ω := F)).exists_general (Y := fun x : s × range d => B ((Angle.node d x.2.1), x.1)) (N := ⊤) (t := 1 - rankOf B)
      (fun _ => by simp) trivial (by linarith [ρ.2]) (by simpa using ρ.1)
    obtain ⟨g, e, o⟩ := exists_away cT (𝒜.countable.union cS) j.symm fun _ => C
    refine ⟨_, o 0, by simpa, fun a m r n => ?_⟩
    rw [← perm_fix (oB _) e, ← Hom.map_inf, Emb.rk_eq, inf_comm]
    have := (le_min (c := 1 - rankOf B - γ) (by linarith) (by simp [corank_eq]; linarith [(hs m).1 (Angle.spot d r)])).trans (gen (⟨a, m⟩, ⟨r, n⟩)).ge
    rw [excess_eq_rank_sub_rank_inf₂] at this; linarith
  have off : On 𝒜.sitesᶜ C := On.mono oC (by simp)
  have small := Z.rk_le_cells (X := fun θ a => B (θ, a) ⊓ C) (Γ := Δ ⊓ C.right _) (ξ := γ * ε) (m := 0) (fun _ _ => Class.inf _ (k.off _) off) (empty_subset _)
    (Subset.refl (range d)) (by simp) ⟨ε0.le, εv⟩ (fun _ m => (hs m).2.2) (by simpa [mul_div_cancel₀, d0.ne'] using k₁) (by simp) (fun a m => by
      rw [Z.cond_inf (fun _ => k.off _) fun _ => off]
      exact (excess_mono₃ le_rfl (inf_le_inf_left _ (Z.le_glue fun _ => le_rfl))).trans ((excess_inf_right_le ..).trans (hs m).2.1)) gen
  obtain ⟨U, u, cU, oU⟩ := exists_sites (fun _ : Unit => C) fun _ => oC
  obtain ⟨Γ, f, o, e⟩ := f.exists_off cS cU (Set.disjoint_right.2 u) fun _ _ => oA _
  have pow : C.right (Fin v) = C.pow _ := by ext; simp [Unique.forall_iff]
  have f : Z.Fits (d, ε) (rk C * (ξ + γ)) (Γ ⊓ C.right _) fun θ a => A (θ, a) := Eventually.mono f fun a f => by
    have o' : On (𝒜.sites ∪ S) (Z.cond v a d ε fun θ => A (θ, a)) :=
      Class.finsetInf _ fun _ _ => Class.sup _ (Class.left _ (On.inl (Z.on_arc ..))) (Class.right _ (On.inr (oA _)))
    refine (excess_mono₃ le_rfl (inf_le_left (b := C.right _))).trans ?_
    rw [pow, excess_inf_pow₃ (On.indep_compl (oU ()) o).symm (On.indep_compl o' oC), mul_comm, mul_assoc]; exact mul_le_mul_of_nonneg_left f (rk_nonneg _)
  refine ⟨_, (f.sup f').mono ε0.le (by rw [rC, show Leaf.corank B = 1 - rankOf B from rfl]; nlinarith [v.cast_nonneg (α := ℝ), ρ.1]) le_rfl,
    (excess_triangle₄ _ (C.right _ ⊔ Δ) _).trans ((add_le_add le_rfl (excess_sup_right_le ..)).trans ?_)⟩
  rw [excess_eq_rank_sub_rank_inf₂ (C.right _), inf_of_le_right inf_le_right, inf_comm, ← excess_eq_rank_sub_rank_inf₂]
  have m : exc (C.right (Fin v)) Γ = rk C * exc ⊤ Γ := by
    rw [pow, excess_eq_rank_sub_rank_inf₂, inf_comm, rk_inf_pow (On.indep_compl (oU ()) o).symm, rk_pow, corank_eq]; ring
  have d1 : (d : ℝ) * (ε / d * (1 - γ)) = ε * (1 - γ) := by field_simp
  have := rk_sup_add_inf Δ (C.right _)
  simp only [card_range, Nat.card_unique, Nat.cast_one, d1, zero_div, mul_zero, rk_right, Nat.card_fin, rC] at small this
  rw [m, e, rC, corank_eq, sup_comm, show Leaf.corank B = 1 - rankOf B from rfl, Nat.card_prod, Nat.card_fin, Nat.card_unique, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left r (sub_nonneg.2 ρ.2), mul_le_mul_of_nonneg_left k₁ γ0.le, mul_nonneg ρ.1 γ0.le]

theorem Standard.le_excess_cond (s : Z.Standard) {X : F.Sub ι} {Y : Adele → F.Sub ι} (o : On 𝒜.sitesᶜ X) (o' : ∀ θ, On 𝒜.sitesᶜ (Y θ)) (z : 0 < d) (p : 0 ≤ δ) (l : δ ≤ v) (a) :
    δ * (avg d fun θ => exc X (Y θ)) ≤ exc ((𝒜.polys (Fin v) δ).tens X) (Z.cond v a d δ Y) := by
  have le (Y : Adele → F.Sub ι) : (𝒜.kernel (Fin v) v a δ).left ι ≤ Z.cond v a d δ Y :=
    Finset.le_inf fun r m => le_sup_of_le_left (left_mono (s.zeros_le a (mem_range.1 m) p l))
  have top : 𝒜.polys (Fin v) δ ⊔ 𝒜.kernel (Fin v) v a δ = ⊤ := top_unique fun x _ => by
    have q := IsMonic.root (Q := .N τ) (.adm a) p
    exact Lin.Sub.mem_sup.2 ⟨_, 𝒜.rem_mem_polys q x, _, by simp [kernel_eq_ker, 𝒜.jet_eq_rem (.adm a) p, 𝒜.rem_of_mem q (𝒜.rem_mem_polys q x)], add_sub_cancel ..⟩
  have e : (𝒜.kernel (Fin v) v a δ).left ι ⊔ X.right _ = Z.cond v a d δ fun _ => X := by
    refine eq_of_le_of_rk_le (sup_le (le _) (Z.le_glue fun _ => le_rfl)) ?_
    have a₁ := Z.corank_cond (a := a) (fun _ => o) z p l
    have a₂ := corank_mul (On.indep_compl (on_kernel (κ := Fin v) (v := v) (α := a) (ε := δ) 𝒜) o)
    rw [avg_const z, corank_eq] at a₁; rw [corank_eq, corank_eq, 𝒜.rk_kernel (.adm _) p l (by simp), Nat.card_fin] at a₂; linarith
  have sub : (Z.cond v a d δ fun θ => X ⊔ Y θ) ≤ (𝒜.polys (Fin v) δ).tens X ⊔ Z.cond v a d δ Y := by
    rw [Z.cond_sup (fun _ => o) o' z p l, ← e, ← top_tens, ← top, sup_tens (On.indep_compl (on_polys 𝒜) o) (On.indep_compl (on_kernel 𝒜) o)]
    exact sup_le (sup_le (le_sup_of_le_right (le _)) (sup_le_sup_left (inf_le_of_left_le (le _)) _)) le_sup_right
  have : (avg d fun θ => exc X (Y θ)) = avg d fun θ => exc ⊤ (Y θ) - exc ⊤ (X ⊔ Y θ) := by simp only [corank_eq, sub_sub_sub_cancel_left]; rfl
  rw [this, avg_sub, mul_sub, ← Z.corank_cond (a := a) o' z p l, ← Z.corank_cond (a := a) (fun θ => Class.sup _ o (o' θ)) z p l, corank_eq, corank_eq, exc]
  linarith [rk_mono sub]

theorem sum_chain_le {X : ℕ → F.Sub ι} (h : Antitone X) (C : ℕ → F.Sub ι) (k) : ∑ j ∈ range k, exc (X j) (X (j + 1) ⊔ C j) ≤ exc (X 0) ((range k).inf C) := by
  refine (sum_le_sum fun j m => ?_).trans ((sum_range_sub' (fun j => exc (X j) ((range k).inf C)) k).trans_le (sub_le_self _ (exc_nonneg ..)))
  refine (excess_mono₃ le_rfl (sup_le_sup_left (Finset.inf_le m) _)).trans_eq ?_
  simp only [exc, ← sup_assoc, sup_of_le_left (h j.le_succ)]; ring

theorem Standard.chain_le (s : Z.Standard) {X : Adele → Qbar → F.Sub Unit} {Γ W : ℕ → F.Sub ι} {G : F.Sub (Fin v)} {D} {α : ℕ → Qbar} {ε : ℝ} (z : 0 < d) (p : 0 ≤ δ) (l : δ ≤ v)
    (j : Disjoint 𝒜.sites T) (oX : ∀ θ a, On (𝒜.sites ∪ T)ᶜ (X θ a)) (oΓ : ∀ j, On 𝒜.sitesᶜ (Γ j)) (oW : ∀ j, On T (W j)) (oG : On Tᶜ G) (anti : Antitone Γ)
    (rW : ∀ j, exc ⊤ (W j) = ε) (fit : ∀ j, exc (G.left Unit) (Z.cond v (α j) d δ (X · (α j))) ≤ ξ)
    (diag : ∀ j, D ≤ (𝒜.kernel (Fin v) v (α j) δ).left ι ⊔ (W j).right _) (k) :
    δ * ∑ j ∈ range k, (avg d fun θ => exc (Γ j) (Γ (j + 1) ⊔ W j ⊔ (X θ (α j)).pow ι)) ≤ exc ((𝒜.polys (Fin v) δ).left ι) (G.left ι ⊔ D) + k * (ξ * ε) := by
  let C j := Z.cond v (α j) d δ fun θ => Γ (j + 1) ⊔ W j ⊔ (X θ (α j)).pow ι
  have o θ a : On 𝒜.sitesᶜ (X θ a) := On.mono (oX θ a) (by simp)
  rw [mul_sum]
  refine (sum_le_sum fun n _ => ?_).trans ((sum_chain_le (X := fun j => (𝒜.polys (Fin v) δ).tens (Γ j)) (fun _ _ l => inf_le_inf_left _ (right_mono (anti l))) C k).trans
    ((excess_triangle₄ ..).trans (add_le_add (excess_mono₃ inf_le_left le_rfl) ((excess_finsetInf_right_le_sum ..).trans ((sum_le_sum (g := fun _ => ξ * ε) fun n _ => ?_).trans (by simp))))))
  · exact (s.le_excess_cond (oΓ n) (fun _ => Class.sup _ (Class.sup _ (oΓ _) (On.compl (oW n) j)) (Class.pow _ (o ..))) z p l (α n)).trans
      (excess_mono₃ le_rfl (sup_le (inf_le_of_right_le (Z.le_glue fun _ => right_mono (le_sup_of_le_left le_sup_left))) le_rfl))
  let H := (range d).inf fun r => Z.arc v (α n) d r δ ⊔ (X (Angle.node d r) (α n)).pow _
  have e (κ : Type) [Finite κ] : H.left κ = Z.cond v (α n) d δ fun θ => (X θ (α n)).pow κ := by simp [H, glue, left_finsetInf, left_sup]
  have oH : On Tᶜ H := Class.finsetInf _ fun _ _ => Class.sup _ (On.compl (Z.on_arc ..) j.symm) (Class.pow _ (On.mono (oX ..) (by simp)))
  have f : exc G H ≤ ξ := by
    have u (Y : F.Sub Unit) : Y.pow Unit = Y := by ext; simp
    have := fit n; have e := e Unit; simp only [u] at e; simpa [← e] using this
  have w : (W n).right _ ≤ C n := Z.le_glue fun _ => right_mono (le_sup_of_le_left le_sup_right)
  have : D ≤ C n := (diag n).trans (sup_le (Finset.le_inf fun r m => le_sup_of_le_left (left_mono (s.zeros_le _ (mem_range.1 m) p l))) w)
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 this, add_zero]
  refine (excess_mono₃ le_rfl (sup_le ((e ι).trans_le (Z.glue_mono fun _ => right_mono le_sup_right)) w)).trans ?_
  rw [exc, ← sup_assoc, ← left_sup, rk_left_sup_right (On.indep_compl (oW n) (Class.sup _ oG oH)).symm, rk_left_sup_right (On.indep_compl (oW n) oH).symm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right f (rW n ▸ exc_nonneg ..))
  rw [← rW n, corank_eq, exc]; ring

variable [Complete F] [IsRich F]

variable (𝒜) in
@[simps] def lineOf : Line τ F where
  sites := 𝒜.sites
  zeros v := 𝒜.kernel (Fin v) v
  polys v := 𝒜.polys (Fin v)
  mulBy v w α ε := 𝒜.oper (Fin v) (Fin w) fun i p => (Width.N τ).root α ε i * p
  model := ⟨F, inferInstance, inferInstance, inferInstance, .id F, 𝒜, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem SectionRankLe.bounded (h : Z.SectionRankLe A v ξ c) (s : Z.Standard) [HasLim A] (o : ∀ z, On 𝒜.sitesᶜ (A z)) (v0 : 0 < v) (ξ0 : 0 ≤ ξ) (M) : (lineOf 𝒜).Bounded A v M (c + M * ξ) := by
  obtain ⟨g, j, diag⟩ := exists_diagonal 𝒜
  obtain ⟨S, hS, cS, oS⟩ := exists_sites A o
  have cT := 𝒜.countable.image g
  obtain ⟨u, ju⟩ := Site.exists_disjoint cS (𝒜.countable.union cT)
  have ⟨j₁, j₂⟩ := Set.disjoint_union_left.1 ju
  obtain ⟨w, w₁, w₂⟩ := Site.exists_glue₂ 𝒜.countable cS g u (Set.disjoint_right.2 hS) j₂
  have oA z := On.image (oS z) u
  intro η p
  obtain ⟨γ, ⟨γ0, hγ⟩, -⟩ := ((eventually_small (M + 3) p).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_grid.1 ((h.copy o (fun z => On.compl (oA z) j₁) γ γ0).and ((eventually_fine v0).and (tendsto_order.eventually (eventually_small 1 γ0))))] with d h
  obtain ⟨δ, ⟨G, f, r⟩, ⟨d0, δ0, δv⟩, -, hδ⟩ := h.exists
  obtain ⟨G', f, oG', e⟩ := f.exists_off (cS.image u) cT (Set.disjoint_union_left.2 ⟨j, j₂.symm⟩) fun _ _ => oA _
  obtain ⟨G, oG, rfl⟩ : ∃ G : F.Sub (Fin v), On (g '' 𝒜.sites)ᶜ G ∧ G.left Unit = G' := ⟨G'.comap (.pull Prod.fst), Class.comap _ oG', by ext; simp [Unique.forall_iff]⟩
  rw [← e, ← left_top, excess_left₂, Nat.card_unique, Nat.cast_one, one_mul] at r
  filter_upwards [eventually_small (c + γ) (mul_pos δ0 γ0), eventually_small 1 (η := v) (mod_cast v0)] with ε ⟨ε0, hε⟩ ⟨_, εv⟩
  refine ⟨(eventually_cofinite.1 f).toFinset, fun k α Γ mass _ good anti => ?_⟩
  obtain ⟨D, low, van⟩ := diag v v (δ + ε) δ δ0.le (v - δ) (sub_nonneg.2 δv) (by simp)
  obtain ⟨y, fix, oΓ⟩ := exists_away (cT.union (cS.image u)) 𝒜.countable (Set.disjoint_union_left.2 ⟨j.symm, j₁.symm⟩) fun n => perm w (Γ n)
  have := s.chain_le (X := fun θ a => perm u (A (θ, a))) (W := fun n => perm g (𝒜.kernel (Fin v) v (α n) ε)) (ε := ε) (ξ := (ξ + γ) * δ) d0 δ0.le δv j (fun _ _ => On.compl (oA _) ju) oΓ
    (fun _ => On.image (on_kernel 𝒜) g) oG (fun _ _ l => by simpa using anti l) (fun _ => by simp [corank_eq, 𝒜.rk_kernel (κ := Fin v) (v := v) (.adm _) ε0.le (by linarith) (by simp)])
    (fun n => by simpa using good n) (fun n => van (α n) δ δ0.le ε ε0.le le_rfl) k
  have back n z : exc (perm y (perm w (Γ n))) (perm y (perm w (Γ (n + 1))) ⊔ perm g (𝒜.kernel (Fin v) v (α n) ε) ⊔ (perm u (A z)).pow _) =
      exc (Γ n) (Γ (n + 1) ⊔ 𝒜.kernel (Fin v) v (α n) ε ⊔ (A z).pow _) := by
    rw [← perm_fix (On.inr (oA z)) fix, ← perm_fix (On.inl (On.image (on_kernel 𝒜) g)) fix, ← On.congr (oS z) w₂, ← On.congr (on_kernel 𝒜) w₁]
    simp only [← Lax.map_pow, ← Hom.map_sup, Emb.excess_hom_eq]
  have up : exc ((𝒜.polys (Fin v) δ).left (Fin v)) (G.left _ ⊔ D) ≤ δ * δ + (c + γ) * (δ + ε) := by
    have i {X : F.Sub (Fin v)} (o : On (g '' 𝒜.sites)ᶜ X) t : Indep X (perm g (𝒜.polys (Fin v) t)) := (On.indep_compl (On.image (on_polys 𝒜) g) o).symm
    refine (excess_triangle₄ ..).trans (add_le_add ?_ ((excess_mono₃ low le_rfl).trans ((excess_sup_right_le ..).trans ?_)))
    · rw [← tens_top, exc_tens_right_eq_rk_mul .top_right (i (On.compl (on_polys 𝒜) j.symm) _), corank_eq, Emb.rk_eq, 𝒜.rk_polys δ0.le (by simpa),
        𝒜.rk_polys (sub_nonneg.2 δv) (by simp [δ0.le])]; simp
    · refine (excess_mono₃ (top_tens _).ge (inf_le_left : G.tens (perm g (𝒜.polys (Fin v) (δ + ε))) ≤ _)).trans ?_
      rw [← Lin.Sub.tens, exc_tens_left_eq_mul_rk .top_left (i oG _), Emb.rk_eq, 𝒜.rk_polys_eq_min (by positivity)]
      exact mul_le_mul r (min_le_left ..) (by positivity) ((exc_nonneg ..).trans r)
  simp only [back, avg, Angle.coe_node] at this
  simp only [expect_eq_sum_div_card, card_range, lineOf_zeros]
  refine le_of_mul_le_mul_left (this.trans ?_) δ0
  nlinarith [mul_le_mul_of_nonneg_right mass (show 0 ≤ (ξ + γ) * δ by positivity), mul_le_mul_of_nonneg_left hγ δ0.le, mul_le_mul_of_nonneg_left hδ δ0.le]

end RankTwoForms.Integers.Orbits.Cover
