import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Multiplication
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
import Gln.GaussianModel.SteinbergForms.Lamination.CanonicalBundles

noncomputable section
namespace SteinbergForms.Minors
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory Function Matrix Kronecker Set
open scoped NNReal

structure TwoBlocks (ι κ V : Type) where
  l : ι ↪ V
  r : κ ↪ V
  bijective : Bijective (Sum.elim l r)

namespace TwoBlocks

variable {ι κ V : Type} (S : TwoBlocks ι κ V) {X : V → Type}

abbrev of (e : ι ↪ V) : TwoBlocks ι {v // v ∉ range e} V := ⟨e, .subtype _, e.2.sumElim Subtype.val_injective fun a b h => b.2 ⟨a, h⟩,
  fun v => (em (v ∈ range e)).elim (fun ⟨a, h⟩ => ⟨.inl a, h⟩) fun h => ⟨.inr ⟨v, h⟩, rfl⟩⟩

abbrev swap : TwoBlocks κ ι V := ⟨S.r, S.l, by simpa using S.bijective.comp (Equiv.sumComm κ ι).bijective⟩

include S in
theorem forall_iff {p : V → Prop} : (∀ v, p v) ↔ (∀ a, p (S.l a)) ∧ ∀ b, p (S.r b) := S.bijective.2.forall.trans Sum.forall

variable (X) in
def equiv : (∀ v, X v) ≃ (∀ a, X (S.l a)) × ∀ b, X (S.r b) := (Equiv.piCongrLeft X (.ofBijective _ S.bijective)).symm.trans (Equiv.sumPiEquivProdPi _)

def glue (y : ∀ a, X (S.l a)) (x : ∀ b, X (S.r b)) : ∀ v, X v := (S.equiv X).symm (y, x)

@[simp] theorem glue_l (y x a) : S.glue (X := X) y x (S.l a) = y a := congrArg (·.1 a) ((S.equiv X).apply_symm_apply (y, x))

@[simp] theorem glue_r (y x b) : S.glue (X := X) y x (S.r b) = x b := congrArg (·.2 b) ((S.equiv X).apply_symm_apply (y, x))

@[simp] theorem glue_self (z : ∀ v, X v) : S.glue (fun a => z (S.l a)) (fun b => z (S.r b)) = z := (S.equiv X).symm_apply_apply z

variable [Fintype ι] [Fintype κ] [Fintype V]

theorem prod_eq {M : Type*} [CommMonoid M] (x : V → M) : ∏ v, x v = (∏ a, x (S.l a)) * ∏ b, x (S.r b) :=
  (S.bijective.prod_comp x).symm.trans (Fintype.prod_sum_type _)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [DecidableEq ι] [DecidableEq κ] [DecidableEq V]

theorem bop_prod_eq_mul {U : V → Set Site} (d : Pairwise fun a b => Disjoint (U a) (U b)) {x : V → Bop K} (o : ∀ a, (x a).On (U a)) :
    Bop.prod .univ x = (.prod .univ fun a => x (S.l a)) * .prod .univ fun b => x (S.r b) := by
  have k (F : Finset ι) : Bop.prod (F.map S.l ∪ .map S.r .univ) x = .prod (F.map S.l) x * .prod (.map S.r .univ) x := by
    induction F using Finset.induction with
    | empty => simp
    | insert a F n ih =>
      have this (b) : S.r b ≠ S.l a := S.bijective.1.ne Sum.inr_ne_inl
      rw [Finset.map_insert, Finset.insert_union, Bop.prod_insert d o (by simp [n, this]), ih, Bop.prod_insert d o (by simpa), mul_assoc]
  rw [← Bop.prod_map d o, ← Bop.prod_map d o, ← k]
  exact congrArg (Bop.prod · x) (Finset.eq_univ_of_forall (S.forall_iff.2 (by simp))).symm

theorem isFn_glue {Q : Type} [Leaf Q] {𝕜} {y : Q → ι → Hs₂} {x : Q → κ → Hs₂} (a : IsFn 𝕜 y) (b : IsFn 𝕜 x) :
    IsFn 𝕜 fun q => (S.glue (y q) (x q) : V → Hs₂) :=
  isFn_pi (S.forall_iff.2 ⟨fun v => by simpa using (isFn_apply v).comp a, fun v => by simpa using (isFn_apply v).comp b⟩)

theorem isFn_restrict : IsFn ⊥ fun z : V → Hs₂ => z ∘ S.l := isFn_pi fun _ => isFn_apply _

theorem glue_mem {y : ι → Hs₂} {x : κ → Hs₂} {R R'} (a : y ∈ region _ R) (b : x ∈ region _ R') : S.glue y x ∈ region (V → Hs₂) (R ⊔ R') :=
  mem_region_pi.2 (S.forall_iff.2 ⟨by simpa using mem_region_pi.1 (region_mono le_sup_left a), by simpa using mem_region_pi.1 (region_mono le_sup_right b)⟩)

theorem disjoint {U : V → Set Site} (d : Pairwise fun a b => Disjoint (U a) (U b)) : Disjoint (⋃ a, U (S.l a)) (⋃ b, U (S.r b)) :=
  disjoint_iUnion_left.2 fun _ => disjoint_iUnion_right.2 fun _ => d (S.bijective.1.ne Sum.inl_ne_inr)

section

variable {J : V → Jets K Hs₂} (d : Pairwise fun a b => Disjoint (J a).chart.sites (J b).chart.sites)

abbrev jets : Jets K (ι → Hs₂) := .pi (fun a => J (S.l a)) (d.comp_of_injective S.l.2)

theorem disjoint_charts : Disjoint (S.jets d).chart.sites (S.swap.jets d).chart.sites :=
  (Finset.disjoint_biUnion_left ..).2 fun _ _ => (Finset.disjoint_biUnion_right ..).2 fun _ _ => d (S.bijective.1.ne Sum.inl_ne_inr)

theorem renames : (Jets.pi J d).chart.Renames ((S.jets d).chart.tens _ (S.disjoint_charts d)) fun i => S.equiv fun v => (J v).Idx i where
  sites := by
    change Finset.biUnion _ _ = Finset.biUnion _ _ ∪ Finset.biUnion _ _
    ext; simpa using S.bijective.2.exists.trans Sum.exists
  joins _ _ _ _ _ := by simp only [Chart.joins_tens, Chart.joins_pi]; exact S.forall_iff

variable {𝕜 : Coef} {f : (V → Hs₂) → Cl} {i : σ} {x : κ → Hs₂} {R R' : ℕ}

variable (x) in
def coeff (u : (S.swap.jets d).Idx i) (f : (V → Hs₂) → Cl) (y : ι → Hs₂) : Cl := (S.swap.jets d).jetMap i x (fun c => f (S.glue y c)) u

theorem coeff_mul (u) (θ : (ι → Hs₂) → Cl) (f) : S.coeff d x (i := i) u ((fun z => θ (z ∘ S.l)) * f) = θ * S.coeff d x u f := funext fun y => by
  simpa [coeff, comp_def, Pi.smul_def] using congrFun (((S.swap.jets d).jetMap i x).map_smul (θ y) fun c => f (S.glue y c)) u

theorem coeff_spec (m : 𝕜.Has x) (h : IsFn 𝕜 f) (u) : IsFn 𝕜 (S.coeff d x u f) ∧
    ∀ y w, (S.jets d).jet i y (S.coeff d x u f) w = (Jets.pi J d).jet i (S.glue y x) f (S.glue (X := fun v => (J v).Idx i) w u) := by
  refine outer_induction (p := fun f => IsFn 𝕜 (S.coeff d x u f) ∧ ∀ y w, (S.jets d).jet i y (S.coeff d x u f) w =
    (Jets.pi J d).jet i (S.glue y x) f (S.glue (X := fun v => (J v).Idx i) w u)) h (fun c k f h => ?_) fun f g a b h k => ?_
  · replace h (a) : IsFn 𝕜 _ := (h a).mono bot_le
    have l := isFn_outer (h <| S.l ·); have r := isFn_outer (h <| S.r ·)
    have n : c * (S.swap.jets d).jet i x (outer (f <| S.r ·)) u ∈ 𝕜 := mul_mem k (r.coeff_mem m _)
    have e : S.coeff d x u (c • outer f) = (c * (S.swap.jets d).jet i x (outer (f <| S.r ·)) u) • outer (f <| S.l ·) := by
      rw [show c • outer f = (fun z => (c • outer (f <| S.l ·)) (z ∘ S.l)) * fun z => outer (f <| S.r ·) (z ∘ S.r) by ext; simp [outer, S.prod_eq, mul_assoc],
        coeff_mul]
      ext; simp [coeff, comp_def, Jets.jetMap_eq _ r]; ring
    refine e ▸ ⟨(isFn_const n).mul l, fun y w => ?_⟩
    rw [Jets.jet_const_smul _ n l, Jets.jet_const_smul _ k (isFn_outer h)]
    rw [Jets.jet_outer _ _ h, Jets.jet_outer _ _ (h <| S.l ·), Jets.jet_outer _ _ (h <| S.r ·)]
    simp [S.prod_eq]; ring
  · rw [show S.coeff d x u (f + g) = S.coeff d x u f + S.coeff d x u g from funext fun _ => congrFun (map_add (Jets.jetMap _ i x) _ _) u]
    exact ⟨h.1.add k.1, fun y w => by simp only [Jets.jet_fn_add _ h.1 k.1, Jets.jet_fn_add _ a b, Pi.add_apply, h.2, k.2]⟩

theorem coeff_mem (m : 𝕜.Has x) (n : x ∈ region _ R') {τ t} {ρ : _ → ℝ≥0} (h : f ∈ Sec 𝕜 (region _ (R ⊔ R')) τ)
    (l : ∀ y ∈ region _ R, ∀ c ∈ region _ R', τ (S.glue y c) ≤ size t i * ρ y) (u) :
    S.coeff d x (i := i) u f ∈ Sec 𝕜 (region _ R) fun y => size (t + Fintype.card (Var (κ → Hs₂)) * (R' + 1)) i * ρ y := by
  refine ⟨(S.coeff_spec d m h.1 u).1, fun y r => ?_⟩
  obtain ⟨𝕜', a, b⟩ := ((Coef.eventually_has y).and (eventually_ge_atTop 𝕜)).exists
  have k := (h.1.mono b).comp (S.isFn_glue (isFn_point a) isFn_id)
  rw [coeff, Jets.jetMap_eq _ k]
  beta_reduce; rw [size_add, mul_right_comm]
  exact (nnnorm_le_pi_nnnorm _ u).trans (Jets.jet_le _ ⟨k, fun c o => (h.2 _ (S.glue_mem r o)).trans (l y r c o)⟩ n)

theorem lies {α : Type} {Λ} {s : α → _} (h : (Jets.pi J d).Lies Λ s) {Λ' : σ → Set (α → (ι → Hs₂) → Cl)} (m : 𝕜.Has x)
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ i, (∀ k, IsFn 𝕜 (f k)) ∧ ∀ u, (fun k => S.coeff d x (i := i) u (f k)) ∈ Λ' i) :
    (S.jets d).Lies Λ' fun k y => s k (S.glue y x) := fun A q p t => by
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun n m => ?_)) (Spanned.test h A (fun n => (n.1, S.glue n.2 x))
    (fun n i => (q n i ⊗ₖ (1 : Matrix (∀ b, (J (S.r b)).Idx i) _ Cl)).submatrix (S.equiv fun v => (J v).Idx i) (S.equiv fun v => (J v).Idx i))
    (fun n m => ((p n m).kronecker .one).submatrix _ _) ?_)
  · exact congrArg (· * _) ((ordOp_renames (S.renames d) _).trans (ordOp_kronecker_one (ordOp_eq_one.1 (S.swap.jets d).chart_one) _ (p n m))).symm
  filter_upwards [l, t] with i l t
  rintro _ ⟨f, k, rfl⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => le_of_eq_of_le (congrArg _ ?_)
    ((norm_le_pi_norm _ fun a => u (S.l a)).trans (t _ ⟨_, (l f k).2 fun b => u (S.r b), rfl⟩))
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine ((S.equiv fun v => (J v).Idx i).symm.sum_comp _).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun w _ => ?_))
  have e (v) := (S.equiv fun v => (J v).Idx i).apply_symm_apply (w, v)
  refine (Fintype.sum_eq_single (fun b => u (S.r b)) fun v o => ?_).trans ?_ <;> simp only [submatrix_apply, e, kroneckerMap_apply]
  · erw [one_apply_ne o.symm]; simp
  · erw [one_apply_eq, mul_one]; exact congrArg _ ((S.coeff_spec d m ((l f k).1 _) _).2 ..).symm

theorem in_mul {r s} {τ : σ → (κ → Hs₂) → ℝ≥0} {ρ : σ → (ι → Hs₂) → ℝ≥0} {ν : σ → (V → Hs₂) → ℝ≥0} (h : (S.swap.jets d).In (fun i => Sec 𝕜 (region _ R) (τ i)) r)
    (k : (S.jets d).In (fun i => Sec 𝕜 (region _ R) (ρ i)) s) (o : ∀ x, (r x).On (↑(S.jets d).chart.sites)ᶜ)
    (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ region _ R, τ i (z ∘ S.r) * ρ i (z ∘ S.l) ≤ ν i z) :
    (Jets.pi J d).In (fun i => Sec 𝕜 (region _ R) (ν i)) fun z => r (z ∘ S.r) * s (z ∘ S.l) := by
  have H := Spanned.mul h k (S.swap.disjoint_charts d) o fun y => by
    obtain ⟨𝕜', m, l⟩ := ((Coef.eventually_has y).and (eventually_ge_atTop 𝕜)).exists
    exact ⟨𝕜', .of_forall fun i => forall_mem_image.2 fun f h u => (h.1.mono l).coeff_mem m _⟩
  refine ((Spanned.rename (S.swap.renames d)).2 (H.comp (fun z : V → Hs₂ => (z ∘ S.r, z ∘ S.l))
    (.of_forall fun i v => mem_image_of_mem fun (v : (κ → Hs₂) × (ι → Hs₂) → _) (z : V → Hs₂) => v (z ∘ S.r, z ∘ S.l)))).mono (l.mono ?_)
  rintro i l _ ⟨_, ⟨_, ⟨_, ⟨φ, h, rfl⟩, _, ⟨θ, k, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have F : IsFn 𝕜 ((fun z : V → Hs₂ => θ (z ∘ S.l)) * fun z => φ (z ∘ S.r)) :=
    (k.1.comp (S.isFn_restrict.mono bot_le)).mul (h.1.comp (S.swap.isFn_restrict.mono bot_le))
  refine ⟨_, ⟨F, fun x n => (nnnorm_mul ..).trans_le (le_trans ?_ (l x n))⟩, funext₂ fun x u => ?_⟩
  · rw [mul_comm]; exact mul_le_mul' (h.2 _ (mem_region_pi.2 fun _ => mem_region_pi.1 n _)) (k.2 _ (mem_region_pi.2 fun _ => mem_region_pi.1 n _))
  obtain ⟨𝕜', m, l⟩ := ((Coef.eventually_has (x ∘ S.r)).and (eventually_ge_atTop 𝕜)).exists
  refine ((congrArg₂ ((Jets.pi J d).jet i · _ ·) (S.glue_self x) (S.glue_self u)).symm.trans ((S.coeff_spec d m (F.mono l) _).2 ..).symm).trans ?_
  rw [coeff_mul, mul_comm]; unfold coeff
  simp only [comp_def, glue_r, Jets.jetMap_eq _ h.1]
  exact congrFun (Jets.jet_const_smul _ ((h.1.mono l).coeff_mem m _) (k.1.mono l) ..) _

end

variable {L : V → Label K Hs₂ Γ LeafGroup} (d : Apart L)

include d in
theorem apart : Apart fun a => L (S.l a) := d.comp_of_injective S.l.2

abbrev block : Label K (ι → Hs₂) (ι → Γ) (ι → LeafGroup) := .pi _ (S.apart d)

theorem cut_preimage {Z : Set (ι → LeafGroup)} (m : MeasurableSet Z) : (Label.pi L d).cut ((· ∘ S.l) ⁻¹' Z) = (S.block d).cut Z * (S.swap.block d).cut univ := by
  have c : Measurable fun g : V → LeafGroup => g ∘ S.l := .of_eval fun _ => measurable_pi_apply _
  have a := S.apart d; have b := S.swap.apart d
  refine sub_eq_zero.1 <| eq_zero_of_generators (f := fun Z => d.cut ((· ∘ S.l) ⁻¹' Z) - a.cut Z * b.cut univ)
    (μ := (Apart.law L).map (· ∘ S.l) + Apart.law fun a => L (S.l a)) generateFrom_pi.symm isPiSystem_pi ⟨fun _ => univ, by simp⟩ ?_
    (fun Z Z' m m' e => ?_) (fun Z m => ?_) Z m
  · rintro _ ⟨Z, m, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at m
    rw [show (· ∘ S.l) ⁻¹' Set.pi univ Z = .pi univ (S.glue (X := fun _ => Set LeafGroup) Z fun _ => univ) by ext; simp [S.forall_iff],
      d.cut_box (by simpa [S.forall_iff]), a.cut_box m, b.cut_univ, S.bop_prod_eq_mul d fun a => (L a).cut_on_allSites _]
    simp
  · rw [preimage_union, d.isCutting.union (c m) (c m') (e.preimage _), a.isCutting.union m m' e]; noncomm_ring
  · rw [measureReal_add_apply, map_measureReal_apply c m, ← a.isCutting.rank_eq m, ← d.isCutting.rank_eq (c m)]
    exact (Bop.rank_sub_le ..).trans (add_le_add le_rfl (Bop.rank_mul_le_left ..))

variable {x : κ → Hs₂}
variable {t : (Label.pi L d).Fun} {s : (S.block d).Fun} {r : (S.swap.block d).Fun} {ρ : σ → (ι → LeafGroup) → (ι → Hs₂) → ℝ≥0} {τ : σ → (κ → Hs₂) → ℝ≥0}

theorem measurable_restrict : Measurable fun g : V → LeafGroup => g ∘ S.l := .of_eval fun _ => measurable_pi_apply _

theorem mul_apply (e : ∀ y, t (S.glue y x) = s y) {θ} (h : IsMult θ) (y) :
    (Label.pi L d).mul (fun i z => θ i (z ∘ S.l)) t (S.glue y x) = (S.block d).mul θ s y := by
  obtain ⟨𝕜₀, k⟩ := Jets.takes_app (h.comp S.isFn_restrict).isOper t
  obtain ⟨𝕜, ⟨m, l⟩, p⟩ := (((Coef.eventually_has x).and (eventually_ge_atTop 𝕜₀)).and (h.comp S.isFn_restrict).eventually_isFn).exists
  obtain ⟨R', n⟩ := exists_region x
  refine (congrFun (Jets.Takes.app_eq (s' := fun y => (Label.pi L d).mul (fun i z => θ i (z ∘ S.l)) t (S.glue y x)) ⟨𝕜, fun R => ?_⟩ h.isOper) y).symm
  obtain ⟨r, k⟩ := k (R ⊔ R')
  use r + Fintype.card (Var (κ → Hs₂)) * (R' + 1)
  refine (congrArg ((S.block d).Lies _) ?_).mp (S.lies d.charts k m ?_)
  · funext k; fin_cases k; exacts [funext e, rfl]
  filter_upwards [p] with i p
  rintro _ ⟨f, k, rfl⟩
  replace k := sec_enlarge k l
  exact ⟨Fin.forall_fin_two.2 ⟨k.1, p.mul k.1⟩, fun u => ⟨S.coeff d.charts x u f, by simpa using S.coeff_mem d.charts m n (ρ := 1) (t := r) k (by simp) u,
    funext (Fin.forall_fin_two.2 ⟨rfl, (S.coeff_mul ..).symm⟩)⟩⟩

theorem only_apply (e : ∀ y, (S.swap.block d).cut univ * t (S.glue y x) = s y) {Z} (m : MeasurableSet Z) (y) :
    (Label.pi L d).only ((· ∘ S.l) ⁻¹' Z) t (S.glue y x) = (S.block d).only Z s y := by
  rw [Cuts.only_apply, S.cut_preimage d m, mul_assoc, e, Cuts.only_apply]

theorem cut_mul (o : (Label.pi L d).only univ t = t) (z) : (S.block d).cut univ * t z = t z := by
  rw [← o, Cuts.only_apply, ← preimage_univ (f := fun g : V → LeafGroup => g ∘ S.l), S.cut_preimage d .univ]
  simp only [← mul_assoc, ← Cuts.cut_inter _ .univ .univ, inter_self]

theorem le_slice (e : ∀ y, t (S.glue y x) = s y) (w : IsWeight ρ) (v : IsWeight fun i (_ : κ → LeafGroup) => τ i)
    (h : (Label.pi L d).Le t fun i g z => τ i (z ∘ S.r) * ρ i (g ∘ S.l) (z ∘ S.l)) : ∃ c, (S.block d).Le s fun i g z => size c i * ρ i g z := by
  obtain ⟨𝕜, m, k⟩ := ((Coef.eventually_has x).and h.eventually).exists
  obtain ⟨R', n⟩ := exists_region x
  obtain ⟨c, v⟩ := v.le R' 1
  have o {Z} := S.only_apply d (Z := Z) fun y => (S.swap.cut_mul d h.only_univ _).trans (e y)
  refine ⟨c + Fintype.card (Var (κ → Hs₂)) * (R' + 1), Jets.Fun.ext fun y => by rw [← o .univ, preimage_univ, h.only_univ, e], 𝕜, .of_fine fun R => ?_⟩
  filter_upwards [Cuts.fine_weight w (R ⊔ R')] with Z z
  replace k := k (R ⊔ R') _ (fun i z => τ i (z ∘ S.r) * ρ i Z.pt (z ∘ S.l)) (S.measurable_restrict Z.measurable)
    (.of_forall fun i g a y b => mul_le_mul_right (z i _ a.1 (mem_region_pi.2 fun _ => mem_region_pi.1 b _)).le _)
  rw [← funext (o Z.measurable)]; simp only [Cuts.only_apply]
  refine ((S.lies d.charts (Jets.In.lies k) m (v.mono ?_)).apply ()).mono (.of_forall fun _ => image_preimage_subset ..)
  rintro i v _ ⟨f, k, rfl⟩
  exact ⟨fun _ => k.1, S.coeff_mem d.charts m n k fun y _ c o => by simpa [comp_def] using mul_le_mul_left (v c o) _⟩

theorem times_apply (o : (Label.pi L d).only univ t = t) (e : ∀ y, t (S.glue y x) = s y) {f} (h : Picard.IsTimes f) (y) :
    (Label.pi L d).times (fun i g z => f i (g ∘ S.l) (z ∘ S.l)) t (S.glue y x) = (S.block d).times f s y := by
  have m (g) := (h.isMult g).comp S.isFn_restrict
  have k : Tendsto (fun π : SimpleFunc (ι → LeafGroup) (ι → LeafGroup) => (Label.pi L d).mix (π.comp _ S.measurable_restrict) fun g =>
      (Label.pi L d).mul (fun i z => f i g (z ∘ S.l)) t) (steps _) (𝓝 ((Label.pi L d).times (fun i g z => f i (g ∘ S.l) (z ∘ S.l)) t)) := by
    refine tendsto_sub_nhds_zero_iff.1 (Jets.tendsto_zero.2 fun R u => ?_)
    obtain ⟨c, b⟩ := t.exists_bdd (R + 1)
    filter_upwards [steps_fine (h.step R (u - c)) (S.block d).bounded] with π p
    refine sub_mem_comm_iff.1 ((h.comp (continuous_pi fun a => continuous_apply (S.l a)) S.measurable_restrict S.isFn_restrict).times_sub_mix fun g w => ?_)
    rw [← LinearMap.sub_apply, ← Jets.mul_sub' (m _) (m _), ← add_sub_cancel c u]
    exact b.mul_of_le ((m _).sub (m _)) ((p (g ∘ S.l) fun _ _ => w _ trivial).mono fun i p z r => p _ (mem_region_pi.2 fun _ => mem_region_pi.1 r _))
  refine tendsto_nhds_unique ((((Jets.continuous_eval _).tendsto _).comp k).congr fun π => ?_) (((Jets.continuous_eval y).tendsto _).comp (h.tendsto_approx s))
  simp only [Function.comp_apply, Cuts.approx, Cuts.mix]
  rw [Finset.sum_subset (π.range_comp_subset_range _) fun g _ n => by rw [(SimpleFunc.preimage_eq_empty_iff ..).2 n]; simp]
  simp only [Jets.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun g _ => S.only_apply d (fun y => (S.swap.cut_mul d (by rw [Cuts.only_mul _ (m g), o]) _).trans
    (S.mul_apply d e (h.isMult g) y)) (π.measurableSet_preimage {g}) y

theorem le_tensor (e : ∀ z, t z = r (z ∘ S.r) * s (z ∘ S.l)) (o : ∀ x, (r x).On (S.block d).allSitesᶜ) (w : IsWeight ρ)
    (a : (S.swap.block d).Le r fun i _ => τ i) (b : (S.block d).Le s ρ) : (Label.pi L d).Le t fun i g z => τ i (z ∘ S.r) * ρ i (g ∘ S.l) (z ∘ S.l) := by
  have only {Z} (m : MeasurableSet Z) (z) : (Label.pi L d).only ((· ∘ S.l) ⁻¹' Z) t z = r (z ∘ S.r) * (S.block d).only Z s (z ∘ S.l) := by
    rw [Cuts.only_apply, S.cut_preimage d m, e, mul_assoc, ← mul_assoc _ (r _), ← Cuts.only_apply, a.only_univ, Cuts.only_apply,
      (((S.block d).cut_on_allSites Z).commute (o _) disjoint_compl_right).left_comm]
  obtain ⟨𝕜, h, k⟩ := (a.eventually.and b.eventually).exists
  refine ⟨Jets.Fun.ext fun z => (only .univ z).trans (by rw [b.only_univ, e]), 𝕜, fun R Z ν m l => ?_⟩
  obtain ⟨n, Y, p, M, D, U, -, E⟩ := w.exists_partition R (S.block d).bounded subset_closure (S.block d).isOpen_window.measurableSet
  have W := (Label.pi L d).isOpen_window.measurableSet
  have N (j) := S.measurable_restrict (M j)
  refine Cuts.in_of_partition _ m (fun j => (N j).inter W) (fun _ _ n => ((D n).preimage _).mono inf_le_left inf_le_left)
    (by rw [← iUnion_inter, ← preimage_iUnion, U]; exact inter_eq_right.2 fun _ w _ _ => w _ trivial) fun j g ⟨z, y, u⟩ => ?_
  rw [Cuts.only_congr ((N j).inter W) (N j) fun _ => and_iff_left, funext (only (M j))]
  replace h := h R _ τ .univ (.of_forall fun _ _ _ _ _ => le_rfl)
  replace k := k R _ (ρ · (g ∘ S.l)) (M j) (.of_forall fun i g' m z n => ((E _ _ m.1 i n).trans (E _ _ y i n).symm).le)
  simp only [← Cuts.only_apply, a.only_univ] at h k
  exact S.in_mul d.charts h k (fun x => (o x).mono (compl_subset_compl.2 subset_union_right)) (l.mono fun _ l => l g ⟨z, u⟩)

end TwoBlocks

end SteinbergForms.Minors
