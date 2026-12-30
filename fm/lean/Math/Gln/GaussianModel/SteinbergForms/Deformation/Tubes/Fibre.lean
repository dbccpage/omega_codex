import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Comparison

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter Topology Abelian Pair
open Fintype (card)
open Maass (Scale)
open scoped Pointwise NNReal

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι α V : Type} [Fintype ι] [Fintype α] [AddCommGroup V] [Module Cl V] {w : ι → ℝ} {σ : Scale} {θ u : ℝ}
  {Θ Θ' : σ → Set (α → MvPowerSeries ι Cl)} {τ : Tub 𝕜 ι} {T : ι → MvPowerSeries ι Cl} {C : ι → ℕ}

def res (l : 𝕜 ≤ 𝕜') (Y : Submodule 𝕜'.int V) : Submodule 𝕜.int V := ⟨Y.toAddSubmonoid, fun c _ => Y.smul_mem ⟨c, int_mono l c.2⟩⟩

theorem span_le_res (l : 𝕜 ≤ 𝕜') (s : Set V) : span 𝕜.int s ≤ res l (span 𝕜'.int s) := span_le.2 (subset_span (R := 𝕜'.int))

variable (𝕜') in
abbrev Pair.lift (τ : Tub 𝕜 ι) : Tub 𝕜' ι := τ.pull 𝕜' (.id ..)

theorem Pair.mem_lift {f} (m : f ∈ τ.E) : f ∈ (τ.lift 𝕜').E := subset_ring ⟨f, m, rfl⟩

theorem Pair.cut_le_lift (l : 𝕜 ≤ 𝕜') {D t} : τ.cut w D t ≤ res l ((τ.lift 𝕜').cut w D t) :=
  cut_le (fun _ m => smul_mem_cut (τ := τ.lift 𝕜') (mem_lift m)) fun _ l _ m => mon_mem_cut (τ := τ.lift 𝕜') l (mem_lift m)

theorem Pair.cut_depth {D D' t} (l : D ≤ D') : τ.cut w D' t ≤ τ.cut w D t :=
  cut_le (fun _ m => by rw [← pow_mul_pow_sub _ l, mul_smul]; exact smul_mem_cut (τ.E.smul_mem m _)) fun _ l _ => mon_mem_cut l

theorem HasIntegralCoeffs.mono (h : HasIntegralCoeffs 𝕜 Θ) (l : 𝕜 ≤ 𝕜') : HasIntegralCoeffs 𝕜' Θ := fun i f m a => integers_mono₅ l (h i f m a)

theorem thin_cube (𝕜 : Coef) (n : Type) [Fintype n] (D : ℕ) : Thin (𝕜.cube n 1) (𝕜.cube n (ℓ ^ D)) (card n * D) := by
  classical
  rw [← columns_one, ← columns_smul_one (pow_mem (natCast_mem 𝕜 ℓ) D)]
  exact thin_span fun j => col_mem ((ℓ : Cl) ^ D • 1) j

theorem Pair.IsTube.bdd_shrink (h : τ.IsTube) (e : τ.Shrinks T w C) : ∀ f ∈ Set.range T, f ∈ bdd ι 𝕜 := Set.forall_mem_range.2 fun i => by
  simpa [← ell_smul (𝕜 := 𝕜), int_smul, inv_smul_smul₀ (pow_ne_zero (C i) ell_ne)] using
    smul_mem_frac (inv_mem (pow_mem (natCast_mem _ ℓ) (C i))) (h.bdd (e.smul i))

theorem Pair.IsTube.join (h : τ.IsTube) (e : τ.Shrinks T w C) (hw : ∀ i, 0 < w i) : (join τ.E T).IsTube ∧ (join τ.E T).degree = τ.degree := by
  have := h.isNoetherianRing
  obtain ⟨c, k⟩ := exists_isog_shrink h.mem e hw
  exact ⟨⟨h.shrink e, h.add (Set.finite_range _) (h.bdd_shrink e)⟩, (h.degree_eq_of_isog hw (h.shrink e) fun t => ⟨_, k t⟩).symm⟩

theorem Pair.IsTube.exists_gens [Nonempty ι] (h : τ.IsTube) (σ : Scale) (hw : ∀ i, 0 < w i) (ν : ℝ) : ∃ b : σ → Finset (MvPowerSeries ι Cl),
    (∀ i, ↑(b i) ⊆ (τ.E : Set (MvPowerSeries ι Cl)) ∧ ∀ D, τ.E.toSubmodule ≤ span 𝕜.int (b i) ⊔ τ.cut w D (ν * σ.N i)) ∧
    Tendsto (fun i => ((b i).card / σ.N i ^ card ι : ℝ)) σ.𝒰 (𝓝 (τ.degree * (vol w * ν⁺ ^ card ι))) := by
  obtain p | p := le_or_gt ν 0
  · exact ⟨fun _ => ∅, fun i => ⟨by simp, fun D => le_sup_of_le_right (le_cut (mul_nonpos_of_nonpos_of_nonneg p (Nat.cast_nonneg _)))⟩, by simp [posPart_eq_zero.2 p]⟩
  obtain ⟨b, B, t, -⟩ := h.exists_degree hw
  rw [posPart_eq_self.2 p.le]
  exact ⟨_, fun _ => B _, ((t.comp ((tendsto_N σ).const_mul_atTop p)).mul (tendsto_card_low' hw (tendsto_N σ) (tendsto_order ..) p)).congr'
    ((N_pos σ).mono fun i n => div_mul_div_cancel₀ (Nat.cast_ne_zero.2 (card_low_pos hw (mul_pos p n)).ne'))⟩

theorem cube_eq_smul (𝕜 : Coef) (n : Type) [Fintype n] (D : ℕ) : 𝕜.cube n (ℓ ^ D) = (ℓ : 𝕜.int) ^ D • 𝕜.cube n 1 := by
  classical
  rw [← columns_one, ← columns_smul_one (pow_mem (natCast_mem 𝕜 ℓ) D), columns, columns, smul_span, ← Set.range_smul]; rfl

theorem smul_sys_le {ν} {τ : α → Tub 𝕜 ι} {D i} : (ℓ : 𝕜.int) ^ D • (sys w ν τ Θ u D i).top ≤ (sys w ν τ Θ u D i).bot :=
  Submodule.map_le_iff_le_comap.2 fun _ m a n => smul_mem_cut (m a n)

theorem exists_space {R : σ → Type} [∀ i, Fintype (R i)] {g : ℕ} {S : ℝ} (p : 0 < u) (s : 0 < S) (h : Tendsto (fun i => card (R i) / (u * σ.N i ^ g)) σ.𝒰 (𝓝 S)) :
    (∀ᶠ i in σ.𝒰, card (R i) ≤ σ.N i ^ (g + 1)) ∧ ∀ᶠ i in σ.𝒰, Nonempty (R i) := by
  refine ⟨?_, (h.eventually_ne s.ne').mono fun i n => Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun e => by simp [e] at n)⟩
  filter_upwards [h.eventually_le_const (lt_add_one S), N_pos σ, (tendsto_N σ).eventually_ge_atTop ((S + 1) * u)] with i a n b
  rw [div_le_iff₀ (by positivity), ← mul_assoc] at a
  grw [b, ← pow_succ'] at a; exact_mod_cast a

namespace Orders

variable (o : Orders ι α)

theorem close_of_copies (h : τ.IsTube) {ψ : α → Germ ι ι Cl} {r : ℕ} {m : ℝ} (a : HasIntegralCoeffs 𝕜 Θ) (b : HasIntegralCoeffs 𝕜 Θ') (p : 0 < u) (n : 0 < r) (t : 0 ≤ θ)
    (c : ∀ᶠ i in σ.𝒰, Copies 𝕜 ψ r (depth θ i) (m * σ.N i ^ card ι) (Θ i) (Θ' i)) :
    Close (sys o.w o.ν (fun _ => τ) Θ u) (sys o.w o.ν (fun a => τ.pull 𝕜 (ψ a).pull) Θ' (r * u)) θ (2 * (card α + 1) * θ * (m / (r * u))) := by
  classical
  have h' (a) : (τ.pull 𝕜 (ψ a).pull).IsTube := let ⟨_, _, _, k, _⟩ := c.exists; (k a).splits.isTube h
  have L := (N_pos σ).mono fun i z => Configuration₂.like_pow (valid_sys (w := o.w) (ν := o.ν) (u := u) (D := depth θ i) (i := i) (fun _ => h) a) (by dsimp; positivity) n
  rw [← zero_add (2 * _ * θ * _)]
  refine .trans (s' := fun D i => (sys o.w o.ν (fun _ => τ) Θ u D i).pow (Fin r)) (fun e z => ⟨r, L.mono fun _ k => k.mono le_rfl (by positivity)⟩) <|
    close_of_tendsto (u := r * u) (g := card ι) (e := fun i => 2 * ((card α + 1) * (m * σ.N i ^ card ι) * depth θ i)) (by positivity)
      (L.mono fun _ k => ⟨k.le', valid_sys h' b⟩) (((tendsto_depth t).const_mul (2 * (card α + 1) * m)).congr' ((N_pos σ).mono fun _ _ => by dsimp; field_simp))
      (le_of_eq (by field_simp)) (c.mono fun i ⟨e, s, B, int, l, eq⟩ => ?_) (by simp [mul_assoc])
  set c := sys o.w o.ν (fun _ => τ) Θ u (depth θ i) i
  let c' := sys o.w o.ν (fun a => τ.pull 𝕜 (ψ a).pull) Θ' (r * u) (depth θ i) i
  have v : c'.Valid := valid_sys h' b
  let Z := span 𝕜.int (.range fun x : Option α × s => part x.1 x.2.1) ⊔ c'.bot
  have z : Z ≤ c'.top := sup_le (span_le.2 (Set.range_subset_iff.2 fun x a _ => integralSeries_le_ring (part_mem (int _ x.2.2) x.1 a))) v.1
  have thin : Thin Z c'.bot ((card α + 1) * (m * σ.N i ^ card ι) * depth θ i) := thin_sup_iff.2 <|
    (thin_span (D := depth θ i) (Z := c'.bot) (x := fun x : Option α × s => part x.1 x.2.1) fun x a _ =>
      smul_mem_cut (τ := τ.pull 𝕜 (ψ a).pull) (integralSeries_le_ring (part_mem (int _ x.2.2) x.1 a))).weaken (by grw [← l]; simp)
  let Φ : (Fin r → α → MvPowerSeries ι Cl) →ₗ[𝕜.int] α → MvPowerSeries ι Cl :=
    .restrictScalars (S := Cl) _ (.pi fun a => comb (ψ a).pull (e · a) ∘ₗ (LinearMap.proj a).compLeft _)
  have ev (f a) : Φ f a = comb (ψ a).pull (e · a) (f · a) := rfl
  have R (a) := (B a).splits.spans_ring h.integralSeries_le
  have K (a) := (B a).splits.spans_cut h.integralSeries_le o.w (depth θ i) (o.ν a * σ.N i)
  rw [two_mul]
  refine .trans (c' := { c' with bot := Z }) (Configuration₂.Hom.near_of_onto (f := Φ) ⟨fun b => Submodule.pi_mono fun _ _ => (valid_sys (fun _ => h) a).2 b, z,
    map_le_iff_le_comap.2 fun f m a _ => (R a _).2 ⟨(f · a), fun j _ => m j trivial a trivial, rfl⟩,
    map_le_iff_le_comap.2 fun f m => mem_sup_right fun a _ => (K a _).2 ⟨(f · a), fun j _ => m j trivial a trivial, rfl⟩, fun b => ?_⟩ (fun f m => ?_)
    (((thin.comap Φ).inf _).mono le_rfl fun f m j _ a _ => ((B a).splits.mem_iff (K a) ((cut_le_self h.mem).trans h.bdd) (c := (f · a))
      fun j => h.bdd (m.1 j trivial a trivial)).1 (m.2 a trivial) j))
    (Configuration₂.Hom.near_of_onto (c := c') (c' := { c' with bot := Z }) (f := .id) ⟨v.2, z, by simp, by simp [Z], by simp⟩ (by simp) (thin.mono inf_le_right le_rfl)).symm
  · have := congrArg (Submodule.map ((part b).restrictScalars 𝕜.int) · ⊔ Z) <| eq (Z.comap ((part b).restrictScalars _)) (fun f m => mem_sup_left (subset_span ⟨(b, ⟨f, m⟩), rfl⟩))
      fun f m => mem_sup_right fun a _ => by rw [map_smul]; exact smul_mem_cut (integralSeries_le_ring (part_mem m b a))
    simp only [Submodule.map_sup, sup_assoc, sup_eq_right.2 (Submodule.map_comap_le _ Z), map_span] at this
    refine Eq.trans (congrArg (· ⊔ Z) ?_) this
    change (Submodule.pi .univ fun _ => span 𝕜.int (part b '' Θ i)).map Φ = _
    simp only [← iSup_map_single, Submodule.map_iSup, map_span, Set.image_iUnion, span_iUnion, Set.image_image]
    congr! 4 with j f; ext1 a
    rw [ev, comb_apply, Fintype.sum_eq_single j fun k n => by simp [n]]
    simp only [LinearMap.coe_single, Pi.single_eq_same, LinearMap.coe_restrictScalars, part_apply]; split <;> simp
  · choose g k e using fun a => (R a _).1 (m a trivial)
    exact mem_sup_left ⟨fun j a => g a j, fun j _ a _ => k a j trivial, funext e⟩

variable [Nonempty α] [Nonempty ι]

theorem close_of_shrink (h : τ.IsTube) (e : τ.Shrinks T o.w C) (m : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u) :
    Close (sys o.w o.ν (fun _ => τ) Θ u) (sys o.w o.ν (fun _ => join τ.E T) Θ u) θ (2 * (∑ i, C i * (o.H / o.w i)) * (τ.degree / u * o.C)) := by
  have := h.isNoetherianRing
  obtain ⟨c, k⟩ := exists_isog_shrink h.mem e o.w_pos
  refine o.close_of_isog (fun _ => h) (fun _ => (h.join e o.w_pos).1) (fun _ => rfl) (fun _ => (h.join e o.w_pos).2) m p
    (c := fun i => c + ∑ j, C j * (depth (o.H / o.w j) i + 1)) ?_
    fun i a => (k _).mono ?_
  · have z (c : ℝ) := (tendsto_const_nhds (x := c)).div_atTop (tendsto_N σ)
    simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_one, add_div, Finset.sum_div, mul_div_assoc, zero_add, add_zero] using (z c).add <|
      tendsto_finsetSum .univ fun j _ => ((tendsto_depth (div_nonneg (zero_le_one.trans o.one_le) (o.w_pos j).le)).add (z 1)).const_mul (C j : ℝ)
  · simp only [depth, div_mul_eq_mul_div]; gcongr; exacts [(o.w_pos _).le, o.ν_le a]

set_option maxHeartbeats 400000 in
theorem exists_free (h : τ.IsTube) (d : 0 < τ.degree) (m : HasIntegralCoeffs 𝕜 Θ) (p : 0 < u) : ∃ P : Fibre σ (Option α),
    P.size = τ.degree / u * o.mass ∧ P.IsFree 𝕜 (fun i => u * σ.N i ^ card ι) (card ι + 1) ∧
    ∀ 𝕜' ≥ 𝕜, ∀ θ ≥ 0, Close (P.conf 𝕜' fun i => u * σ.N i ^ card ι) (sys o.w o.ν (fun _ => τ.lift 𝕜') Θ u) θ 0 := by
  classical
  choose b B t using fun a => h.exists_gens σ o.w_pos (o.ν a)
  let R (i) := Σ a, b a i
  set S := τ.degree / u * o.mass
  have pos : 0 < S := mul_pos (div_pos d p) o.mass_pos
  have T : Tendsto (fun i => (card (R i) / σ.N i ^ card ι : ℝ)) σ.𝒰 (𝓝 (τ.degree * o.mass)) := by
    simp only [R, mass, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    exact tendsto_finsetSum _ fun a _ => t a
  have U : Tendsto (fun i => card (R i) / (u * σ.N i ^ card ι)) σ.𝒰 (𝓝 S) := by simpa only [S, div_mul_eq_mul_div, div_div, mul_comm u] using T.div_const u
  obtain ⟨poly, ne⟩ := exists_space p pos U
  let L (i) : (R i → Cl) →ₗ[Cl] α → MvPowerSeries ι Cl := Fintype.linearCombination _ fun r => Pi.single r.1 r.2.1
  have im (𝕜 : Coef) (i) : (𝕜.cube (R i) 1).map ((L i).restrictScalars _) = .pi .univ fun a => span 𝕜.int (b a i) := by
    simp only [← columns_one, columns, map_span, ← iSup_map_single, ← span_iUnion, ← Set.range_comp]
    congr 1; ext; simp [L, Fintype.linearCombination_apply, Matrix.one_apply, R]
  have onto {𝕜'} (l : 𝕜 ≤ 𝕜') (D i) : (sys o.w o.ν (fun _ => τ.lift 𝕜') Θ u D i).top ≤
      (𝕜'.cube (R i) 1).map ((L i).restrictScalars _) ⊔ (sys o.w o.ν (fun _ => τ.lift 𝕜') Θ u D i).bot := by
    obtain ⟨n, e, s, -⟩ := exists_splits ι l
    rw [im, ← pi_sup]; refine Submodule.pi_mono fun a _ f m => ?_
    obtain ⟨c, k, rfl⟩ := (s.spans_ring h.integralSeries_le f).1 m
    rw [LinearMap.restrictScalars_apply, comb_apply]; refine Submodule.sum_mem _ fun j _ => ?_
    rw [← MvPowerSeries.smul_eq_C_mul]
    obtain ⟨x, p, y, q, E⟩ := mem_sup.1 ((B a i).2 D (k j trivial))
    exact smul_mem _ (e j) (mem_sup.2 ⟨x, span_le_res l _ p, y, cut_le_lift l q, E⟩)
  choose G g using fun b i => exists_columns (inf_le_left (a := 𝕜.cube (R i) 1)
    (b := (span 𝕜.int (part b '' Θ i) ⊔ (sys o.w o.ν (fun _ => τ) Θ u (σ.N i * σ.N i) i).bot).comap ((L i).restrictScalars _))) (one_mem _)
  have int (b i) : Entries 𝕜.int (G b i) := columns_le_one.1 ((g b i).trans_le inf_le_left)
  let P : Fibre σ (Option α) := ⟨⟨R, ⟨_, poly⟩, ne, S, pos⟩, G, Empty, nofun, fun b => ⟨𝕜, .of_forall (int b)⟩, nofun⟩
  have : IsEmpty P.Rel := inferInstanceAs (IsEmpty Empty)
  refine ⟨P, rfl, ⟨this, U, poly, .of_forall fun i b => int b i⟩, fun 𝕜' l θ t => ?_⟩
  have h' := h.extend_field l
  have v (D i) : (P.conf 𝕜' (fun i => u * σ.N i ^ card ι) D i).Valid := ⟨Fibre.bot_le_top nofun, fun b => columns_le_one.2 fun _ _ => int_mono l (int b i _ _)⟩
  have v' (D i) : (sys o.w o.ν (fun _ => τ.lift 𝕜') Θ u D i).Valid := valid_sys (fun _ => h'.1) (m.mono l)
  have T := ((tendsto_depth t).mul T).sub (tendsto_sys o.ν o.w_pos (fun _ => h'.1) (fun _ => h'.2) (tendsto_depth t))
  simp only [div_mul_div_comm, ← sub_div] at T
  refine close_of_tendsto p (.of_forall fun i => ⟨v _ i, v' _ i⟩) T (by simp [mass]) (((tendsto_N σ).eventually_ge_atTop θ).mono fun i n => ?_)
  have le : (sys o.w o.ν (fun _ => τ) Θ u (σ.N i * σ.N i) i).bot ≤ res l (sys o.w o.ν (fun _ => τ.lift 𝕜') Θ u (depth θ i) i).bot := fun f m a _ =>
    cut_le_lift l (cut_depth (Nat.floor_le_of_le (by push_cast; gcongr)) (m a trivial))
  rw [mul_comm (depth θ i : ℝ), show ∑ a, (τ.lift 𝕜').len o.w (depth θ i) (o.ν a * σ.N i) = _ from
    (ordLen_pi fun a => (h'.1.thin o.w_pos (depth θ i) (o.ν a * σ.N i)).fin).symm]
  have top : (𝕜'.cube (R i) 1).map ((L i).restrictScalars _) ≤ .pi .univ fun _ => (τ.lift 𝕜').E.toSubmodule :=
    (im ..).trans_le (Submodule.pi_mono fun a _ => span_le.2 fun _ m => mem_lift ((B a i).1 m))
  refine Configuration₂.Hom.near_sub (f := (L i).restrictScalars _) ⟨(v _ i).2, (v' _ i).1, top, ?_, fun b => le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)⟩
    (onto l ..) ((thin_cube ..).mono le_rfl le_sup_left)
  · dsimp only; rw [iSup_of_empty, sup_bot_eq, cube_eq_smul, map_pointwise_smul]
    exact (smul_mono_right _ top).trans (smul_sys_le (Θ := Θ) (u := u) (τ := fun _ => τ.lift 𝕜'))
  · refine map_le_iff_le_comap.2 (columns_le.2 fun j => ?_)
    obtain ⟨x, p, y, q, E⟩ := mem_sup.1 ((g b i).le (col_mem _ j)).2
    exact mem_sup.2 ⟨x, span_le_res l _ p, y, le q, E⟩
  · refine span_le.2 fun f k => ?_
    obtain ⟨_, r, y, q, E⟩ := mem_sup.1 <| (pi_sup ..).le <| Submodule.pi_mono (fun a _ => (B a i).2 (σ.N i * σ.N i)) <|
      (valid_sys (w := o.w) (ν := o.ν) (u := u) (D := 0) (fun _ => h) m).2 b (subset_span k)
    obtain ⟨x, p, rfl⟩ := (im 𝕜 i).ge r
    exact mem_sup.2 ⟨_, ⟨x, span_le_res l _ ((g b i).ge ⟨p, mem_sup.2 ⟨f, subset_span k, -y, neg_mem q, by simp [← E]⟩⟩), rfl⟩, y, le q, E⟩

end Orders

end SteinbergForms.Deform.Tube
