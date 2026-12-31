import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.OrdinaryLine
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.FarCycles
import Gln.GaussianModel.AllRanks.Heights.FarHeight.LineHeights
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.LegHeights

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far 𝔸 NumberField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι I : Type} [Finite ι] {γ : GL (Fin n) 𝔸} {ε δ t : ℝ} {A : (Sht (matrices L) n).Sub ι}
  {f : FarPoint n → L.Sub ι}

theorem exists_constant (m : Dense.legFunctions _ n A) (v : Sht.HasValues A f) (p : 0 < ε) : ∃ S ∈ generic (matrices L) n, ∀ x ∈ S, ∀ y ∈ S, x.g = y.g → dist (f x) (f y) ≤ ε := by
  obtain ⟨S, s, h⟩ := Dense.dist_values_le m v p
  refine ⟨_, inter_mem s (eventually_isLinear _), fun x a y b e => ?_⟩
  obtain ⟨δ, lin⟩ := a.2.1.exists_linear
  obtain ⟨B, r⟩ := exists_restrictScalarsGL_eq lin
  simpa only [dist_self, zero_add] using h _ a.1 _ b.1 (δ' := δ) (A' := B) r.symm (by rw [← e, r])

theorem tendsto_generic_smul {l : Filter I} {x : I → FarPoint n} (h : Tendsto x l (generic (matrices L) n)) {c : I → Qbar} (ne : ∀ i, c i ≠ 0) :
    Tendsto (fun i => ⟨(x i).g, c i • (x i).α⟩) l (generic (matrices L) n) := by
  obtain ⟨far, lin, inj, le⟩ := (tendsto_generic_iff _).1 h
  refine (tendsto_generic_iff _).2 ⟨far, lin.mono fun i h => ⟨h.1, Submodule.smul_mem _ _ h.2⟩, fun K k => (inj K k).mono fun i h a u b v e => h u v (mul_left_cancel₀ (ne i) ?_),
    fun t ε p => (le t ε p).mono fun i => le_of_eq_of_le (SameCounts.of_alike _ (fun w => ?_) t)⟩
  · simpa [FarPoint.site, Finset.mul_sum, mul_left_comm] using e
  · simpa only [FarModel.scale_zero] using Growth.alike_smul (W := matrices L) (g := (x i).g) (α := (x i).α) (ne i) 0 w

theorem exists_sight_of [Countable I] (lin : γ ∈ linearGL n) {𝒲 : Ultrafilter I} {X u : I → ℝ} {α : I → Fin n → 𝓞 (Fld n)} (tx : Tendsto X 𝒲 atTop) (tu : Tendsto u 𝒲 atTop)
    (gen : Tendsto (fun i => ⟨shrink n (X i), intDir (α i)⟩) 𝒲 (generic (matrices L) n)) (le : ∀ᶠ i in 𝒲, X i * ∑ j, house (α i j : Fld n) ≤ (u i).exp) :
    ∃ s : FarHeightComposite L n, ∀ {ι : Type} [Finite ι] {A : Lin.Sub _ ι} {f t δ}, Sht.HasValues A f →
      (HasSize (s.emb A) t δ ↔ ∀ ε > 0, ∀ᶠ i in 𝒲, HasSize (f ⟨γ * shrink n (X i), intDir (α i)⟩) ((t + ε) * (X i ^ n * u i)) (δ + ε)) := by
  have good := (tx.eventually_ge_atTop 1).and ((tu.eventually_ge_atTop 1).and le)
  obtain ⟨e, range⟩ := (Set.to_countable _).exists_eq_range (𝒲.nonempty_of_mem good)
  have all k := range.ge ⟨k, rfl⟩
  obtain ⟨𝒰, rfl⟩ : ∃ 𝒰 : Ultrafilter ℕ, 𝒰.map e = 𝒲 :=
    ⟨𝒲.map (Function.invFun e), Ultrafilter.coe_injective ((map_congr (m₂ := id) (good.mono fun _ m => Function.invFun_eq (range.le m))).trans map_id)⟩
  have far : (𝒰 : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ le_cofinite_iff_eventually_ne.2 fun k => (eventually_map.1 (tx.eventually_ne_atTop (X (e k)))).mono (by grind)
  let x : IntPoint (matrices L) n := ⟨⟨𝒰, far, fun k => ⟨shrink n (X (e k)), intDir (α (e k))⟩, gen⟩, X ∘ e, u ∘ e, fun k j => α (e k) j, fun k j => (α (e k) j).2, fun _ => rfl,
    (all · |>.1), (all · |>.2.1), (all · |>.2.2), tx, tu⟩
  refine ⟨(FarHeightComposite.second x.far).act ⟨γ⁻¹, inv_mem lin⟩, fun {_ _ _ _ t δ} v => ?_⟩
  have := ModelUltralimit.hasSize_iff (s := t) (δ := δ) ((FarHeight.to_emb_iff (H := x.far)).2 (v.emb_act x.far.toGenericPoint (inv_mem lin)))
  simp only [inv_inv] at this; exact this

abbrev modelOn (L : Lin) [World L] [Arith L] (γ : GL (Fin n) 𝔸) (X m : ℕ) (a : Fin n → Qbar) : FarModel L n := (FarPoint.model (matrices L) ⟨γ * shrink n X, a⟩).scale (Real.log m)

theorem exists_sight (lin : γ ∈ linearGL n) : ∃ s : FarHeightComposite L n, (∀ {ι : Type} [Finite ι] {A : (Sht (matrices L) n).Sub ι}, Dense.legFunctions _ n A → Neutral (s.emb A)) ∧
    ∀ {ι : Type} [Finite ι] {A : Lin.Sub _ ι} {t δ : ℝ} {e}, 0 < t → 0 < δ → HasSize (s.emb A) (t * δ) δ → Sht.gap A e < δ → ∀ᶠ g in fresh e.Frames, ∀ᶠ X : ℕ in hyperfilter ℕ,
      ∃ᶠ a in directions 1, ∃ᶠ b in directions 1, ∀ m : ℕ, 0 < m → ∀ᶠ j in hyperfilter ℕ,
        HasSize (e.eval (constants L).incl (modelOn L γ X m (a + (huge (matrices L)).ξ j • b)) g) (12 * δ * (t * X ^ n * m) * (huge (matrices L)).u j) (5 * δ) := by
  generalize huge (matrices L) = H
  have : (comap intDir (directions (1 : GL (Fin n) 𝔸))).NeBot := comap_neBot fun _ => Far.exists_int
  obtain ⟨D, le⟩ := Ultrafilter.exists_le (comap intDir (directions (1 : GL (Fin n) 𝔸)))
  replace le := tendsto_iff_comap.2 le
  choose a d ne eq small using H.frac
  obtain ⟨𝒲, iff⟩ : ∃ 𝒲 : Ultrafilter (ℕ × (Fin n → 𝓞 (Fld n)) × (Fin n → 𝓞 (Fld n)) × ℕ), ∀ P : _ → Prop,
      (∀ᶠ i in 𝒲.toFilter, P i) ↔ ∀ᶠ X : ℕ in hyperfilter ℕ, ∀ᶠ α in D.toFilter, ∀ᶠ β in D.toFilter, ∀ᶠ j : ℕ in hyperfilter ℕ, P (X, α, β, j) :=
    ⟨(hyperfilter ℕ).bind fun X => D.bind fun α => D.bind fun β => (hyperfilter ℕ).map (X, α, β, ·), fun _ => .rfl⟩
  have tx : Tendsto (Nat.cast : ℕ → ℝ) (hyperfilter ℕ) atTop := tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  have tu : Tendsto H.u (hyperfilter ℕ) atTop := tendsto_atTop_mono (fun j => by linarith [H.big j]) tx
  have dir (α β : Fin n → 𝓞 (Fld n)) (j) : intDir (d j • α + a j • β) = (d j : Qbar) • (intDir α + H.ξ j • intDir β) := by ext; simp [intDir, ← eq, mul_add, mul_assoc]
  have gen : Tendsto (fun i => (⟨shrink n i.1, intDir (d i.2.2.2 • i.2.1 + a i.2.2.2 • i.2.2.1)⟩ : FarPoint n)) 𝒲.toFilter (generic (matrices L) n) := by
    simp only [dir]
    refine tendsto_generic_smul (x := fun i : ℕ × _ × _ × ℕ => ⟨shrink n i.1, intDir i.2.1 + H.ξ i.2.2.2 • intDir i.2.2.1⟩) (fun S m => (iff _).2 ?_) fun _ => Nat.cast_ne_zero.2 (ne _)
    filter_upwards [(tendsto_shrink_stableRecedingFilter.comp tx).eventually (eventually_most _ m)] with X h
    obtain ⟨P, o, ⟨_, m, k⟩, h⟩ := directions_shrink (n := n) X ▸ h
    exact (le.eventually ((o.eventually m k).and (directions_mem 1))).mono fun α x => (le.eventually (directions_mem 1)).mono fun β y =>
      (H.tendsto.eventually (o _ x.1 (intDir β))).mono fun j => h _ (add_mem x.2 (Submodule.smul_mem _ _ y))
  have : Countable (𝓞 (Fld n)) := (RingOfIntegers.basis (Fld n)).repr.injective.countable
  obtain ⟨s, size⟩ := exists_sight_of (𝒲 := 𝒲) (X := fun i => i.1) (u := fun i => 3 * H.u i.2.2.2) lin (fun S m => (iff _).2 ((tx.eventually_mem m).mono (by simp)))
    (fun S m => (iff _).2 (.of_forall fun _ => .of_forall fun _ => .of_forall fun _ => (tu.const_mul_atTop (three_pos (α := ℝ))).eventually_mem m)) gen <|
    (iff _).2 <| .of_forall fun X => .of_forall fun α => .of_forall fun β => by
      filter_upwards [(Real.tendsto_exp_atTop.comp tu).eventually_ge_atTop (X * ∑ i, (house (α i : Fld n) + house (β i : Fld n)))] with j big
      rw [show 3 * H.u j = H.u j + 2 * H.u j by ring, Real.exp_add]
      refine le_trans ?_ (mul_le_mul big (small j) (by positivity) (Real.exp_nonneg _))
      rw [mul_assoc, Finset.sum_mul]; gcongr with i
      have x := house_nonneg (α i : Fld n); have y := house_nonneg (β i : Fld n)
      simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, map_add, map_mul, map_natCast]
      grw [house_add_le, house_nat_mul, house_nat_mul]; nlinarith [(a j).cast_nonneg (α := ℝ), (d j).cast_nonneg (α := ℝ)]
  replace gen := (tendsto_generic_mul _ lin).comp gen
  have pos := (tx.eventually_gt_atTop 0)
  refine ⟨s, fun {ι _ A} m => ?_, fun {ι _ A t δ e} t0 d0 h gap => ?_⟩
  · refine (hasSize_zero.1 ((size (t := 0) (hasValues_val A)).2 fun ε p => (iff _).2 ?_)).elim fun b l => ⟨b, l.antisymm (Degrees.ht_nonneg b)⟩
    obtain ⟨S, mem, near⟩ := exists_constant m (hasValues_val A) (half_pos p)
    refine (((iff _).1 (gen mem)).and pos).mono fun X ⟨h, z⟩ => h.mono fun α h => h.mono fun β h => ?_
    obtain ⟨x, m, e⟩ : ∃ x ∈ S, x.g = γ * shrink n X := h.exists.elim fun _ m => ⟨_, m, rfl⟩
    obtain ⟨r, k⟩ := exists_hasSize (val A x) (half_pos p)
    filter_upwards [h, (((tu.const_mul_atTop three_pos).const_mul_atTop (pow_pos z n)).const_mul_atTop p).eventually_ge_atTop r] with j m' l
    exact (k.move (near x m _ m' e)).mono (by simpa using l) (by simp)
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ × (Fin n → Qbar) × Qbar =>
    e.eventually_gap (constants L).incl (modelOn L γ x.1 x.2.1 x.2.2.1) (frob L (Real.log x.2.1) (val A ⟨γ * shrink n x.1, x.2.2.2 • x.2.2.1⟩))] with g dist
  refine (((iff _).1 (((size (hasValues_val A)).1 h _ (lt_min (mul_pos t0 d0) d0)).and ((((hasValues_val A).tendsto e).comp gen).eventually_le_const gap))).and pos).mono
    fun X ⟨h, z⟩ => le.frequently (h.mono fun α h => le.frequently (h.mono fun β h m m0 => ?_).frequently).frequently
  filter_upwards [h, tu.eventually_gt_atTop 0] with j ⟨h, near⟩ u0
  simp only [Function.comp_apply, dir] at h near
  have q : 0 < t * (X ^ n * (3 * H.u j)) := by positivity
  have tilt := (tiltHt_frob ((hasValues_val A).mem _) q.le (Real.log m)).trans_le (mul_le_mul_of_nonneg_left (h.tiltHt_le q.le) (Real.exp_nonneg _))
  rw [Real.exp_log (by positivity)] at tilt
  replace tilt := tilt.trans (c := 12 * δ * (t * X ^ n * m) * H.u j) (by nth_grw 1 [min_le_left, min_le_right]; exact le_of_eq (by ring))
  refine ((hasSize_tiltHt (by positivity) tilt).move (ε := δ) ((dist (X, m, _, d j)).trans_le ?_)).mono le_rfl (le_of_eq (by field_simp; norm_num))
  dsimp only
  rwa [e.gap_eq_of_alike _ (Growth.alike_smul (Nat.cast_ne_zero.2 (ne j)) _), (hasValues_val A).gap_frob]

end FormsAsCovers.Blur.Thick.Lines
