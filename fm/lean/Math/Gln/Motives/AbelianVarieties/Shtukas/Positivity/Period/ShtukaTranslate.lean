import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Boxes
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.FrobeniusTranslationDefs
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.FrobeniusWeightBound
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Setting
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Fibre

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [Shtuka.HasCross W]
  {φ : W.Fibre I} {τ : ℝ} {s s' δ Δ : I → ℝ} {ω : I → W.Place}

namespace Adic

theorem N_congr {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' : ∀ i, W.Flag (X i)} (h : φ.State Y) (e : φ.Same Y Y') :
    φ.N Y = φ.N Y' :=
  have := h.finite
  le_antisymm ((h.N_le_iff (h.congr e)).2 (h.self.congr (.refl _) e)) (((h.congr e).N_le_iff h).2 (h.self.congr e (.refl _)))

theorem traces (I : Index) (m : Motive) : ∃ C : ℝ, ∀ᶠ _i in (I.𝒰 : Filter I), ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ m.V.S →
    v.frob ∈ m.V.G → ∃ u : ℤ, m.tr (m.V.ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * (v.p : ℝ) ^ (1 : ℝ) :=
  m.traces.imp fun _ h => .of_forall fun _ => by simpa only [Real.rpow_one] using h

theorem hasWeight (I : Index) (m : Motive) : Speed.HasWeight (fun _ : I => m.V) m.tr (fun _ => m.d) 2 where
  small := m.small I
  adjoint := .of_forall fun _ x y => by rw [← m.tr_d, m.d_mul, m.d_d, (m.small I).comm]
  frob := m.traces.imp fun _ h => .of_forall fun _ v a b c d => ⟨m.frob v a c d, by simpa using h v a b c d⟩

theorem dagger (W : HeightedPlaceSystem) [W.HasShtukas] (m : Motive) (hs : ∀ i, 0 < s i) :
    (W.generic I).Bdd (Shtuka.Z W (fun _ => m.V) s) (Shtuka.Z W (fun _ => m.V) s) (fun _ => m.d) 0 :=
  Shtuka.bdd_Z_Z.2 (Speed.dagger (hasWeight I m) hs (Shtuka.lowLattice_β W _ s))

theorem finer_zero (ω : I → W.Place) (Δ : I → ℝ) : (W.fibre I ω Δ).Finer (W.fibre I ω 0) :=
  W.fibre_finer ω 0 le_rfl (.of_forall fun _ => by simp)

theorem map_injective {M : Type} [AddCommGroup M] [Module ℤ_[2] M] {f : M →ₗ[ℤ_[2]] M} (g : M →ₗ[ℤ_[2]] M)
    (h : ∀ x, g (f x) = x) (n : ℕ) : Function.Injective (Res.map n f) :=
  Function.LeftInverse.injective (g := Res.map n g) (Res.mk_surjective.forall.2 fun x => by simp only [Res.map_mk, h])

end Adic

def wide (s : I → ℝ) (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] m.O (S.n i)) :=
  W.move (Res.congr (S.n i) (TensorProduct.rid ℤ_[2] m.O)).toEquiv 
    (m.V.spread W m.V.frame (S.x i) (s i / Module.finrank ℤ_[2] m.O) (S.β τ i))

theorem state_wide (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (τ : ℝ) : φ.State (S.wide s τ) :=
  (W.generic_finer φ).state ((S.state_spreadFlag_frame (fun i => div_pos (hs i) (rank_pos m)) τ).move _)

theorem dim_N_rescaledSpreadFlag (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) : dim (φ.N (S.RescaledSpreadFlag s τ)) = τ := by
  have hs' (i) := div_pos (hs i) (rank_pos m)
  have st := S.state_spreadFlag_frame hs' τ
  let e i := Res.congr (S.n i) (TensorProduct.rid ℤ_[2] m.O)
  have a : (W.generic I).rk (S.wide s τ) (fun _ => .id _) = Module.finrank ℤ_[2] m.O * τ := by
    have r : (W.generic I).rk (Shtuka.spreadFlag W (fun _ => m.V) (fun _ => m.V.frame) (fun i => S.x i)
        (fun i => s i / Module.finrank ℤ_[2] m.O) (S.β τ)) (fun _ => .id _) =
        Module.finrank ℤ_[2] m.O * (W.generic I).rk (S.β τ) fun _ => .id _ := by
      apply Shtuka.Frames.rk_average_eq_finrank_mul <;> first
        | exact (m.small I).frames | exact m.small I | exact S.large_x | exact S.modulus | exact S.state_β _ _
        | exact .of_forall hs'
    rw [S.rk_β _ h le] at r
    rw [← r]
    refine le_antisymm (.trans ((st.move e).rk_mono ?_) ((st.move_mor e).rk_le (st.move e) st fun _ => .id _))
      (.trans (st.rk_mono ?_) ((st.mor_move e).rk_le st (st.move e) fun _ => .id _)) <;>
      exact .of_forall fun i x hx => by simpa using hx
  rw [(S.state_rescaledSpreadFlag hs φ τ).dim_N, (W.generic_finer φ).rk_id (S.state_rescaledSpreadFlag hs _ τ)]
  refine ((S.state_wide hs _ τ).rk_smul (inv_nonneg.2 (rank_pos m).le) _).trans ?_
  rw [a, inv_mul_cancel_left₀ (rank_pos m).ne']

theorem dim_box_Z (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) :
    dim (φ.N (S.box (Shtuka.Z W (fun _ => m.V) s) τ)) = Module.finrank ℤ_[2] m.O * τ := by
  have l := ((zFacts W I m).low hs).toIsLattice
  have st := S.state_box l τ
  rw [((W.generic_finer φ).state st).dim_N, (W.generic_finer φ).rk_id st, ← st.dim_N]
  exact l.dim_N S.modulus (S.t_le τ) (S.size_t h le)

theorem dim_Z (hs : ∀ i, 0 < s i) (φ : W.Fibre I) (h : 0 ≤ τ) (le : τ ≤ 100 * S.top) : dim (φ.N (S.Z s τ)) = τ := by
  have st := (W.generic_finer φ).state (S.state_box ((zFacts W I m).low hs).toIsLattice τ)
  rw [(S.state_Z hs φ τ).dim_N]
  refine (st.rk_smul (inv_nonneg.2 (rank_pos m).le) _).trans ?_
  rw [← st.dim_N, S.dim_box_Z hs φ h le, inv_mul_cancel_left₀ (rank_pos m).ne']

theorem N_Z_congr (hs : ∀ i, 0 < s i) (h : I.HasSize (s' / s) 0) (φ : W.Fibre I) (τ : ℝ) : φ.N (S.Z s τ) = φ.N (S.Z s' τ) :=
  Adic.N_congr (S.state_Z hs φ τ) <| (W.generic_finer φ).same (((zFacts W I m).scale hs h _ _ S.modulus (S.t_le τ)).smul _).symm

abbrev right (ω : I → W.Place) (j : I → ℕ) (i : I) : Res ℤ_[2] m.O (S.n i) →+ Res ℤ_[2] m.O (S.n i) :=
  Res.map (S.n i) (.mulRight ℤ_[2] (m.V.ρ (W.frob (ω i)) ^ j i))

theorem right_injective (d : Shtuka.DegOne W (fun _ => m.V) ω) (j : I → ℕ) : Function.Injective (φ.hom (S.right ω j)) :=
  hom_injective <| Eventually.mono d fun i d => by
    obtain ⟨u, hu⟩ := ((m.V.isUnit d).pow (j i)).exists_right_inv
    exact Adic.map_injective (.mulRight ℤ_[2] u) (fun x => by simp only [LinearMap.mulRight_apply, mul_assoc, hu, mul_one]) _

theorem cross' {p j : I → ℕ} {x' y : I → ℝ} (hp : Shtuka.Good (fun _ => m.V) p) (pp : ∀ i, 0 < y i)
    (hy : ∀ᶠ i in I.𝒰, (p i : ℝ) ^ j i = y i) (hx : I.Admissible x') (e : ∀ i, y i * x' i = S.x i) (hs : ∀ i, 0 < s i)
    (hΔ : ∀ k : ℕ, ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s i / y i) (τ : ℝ) : Shtuka.HoldsAtPlacesOverPrimeSequence W (fun _ => m.V) p fun ω =>
    (W.fibre I ω Δ).Mor (S.box (Shtuka.Z W (fun _ => m.V) fun i => s i / y i) τ) (S.wide s τ) (S.right ω j) := by
  have pos (i) := div_pos (hs i) (pp i)
  have hV := m.small I
  have lβ := Shtuka.lowLattice_β (I := I) W ℤ_[2]
  have hΔ (k : ℕ) : ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s i / y i / Module.finrank ℤ_[2] m.O := by
    filter_upwards [hΔ (k + 1), I.eventually_ge (Module.finrank ℤ_[2] m.O)] with i a b
    rcases le_total (Δ i * I.U i ^ k) 0 with h | h
    · exact h.trans (div_pos (pos i) (rank_pos m)).le
    · exact (le_div_iff₀ (rank_pos m)).2 ((mul_le_mul_of_nonneg_left b h).trans (by rwa [mul_assoc, ← pow_succ]))
  let N := m.V.ker (m.V.expo + 1)
  have : Finite (GalQ ⧸ N) := Subgroup.quotient_finite_of_isOpen _ (m.V.isOpen_ker _)
  have fr (q : {q : GalQ ⧸ N // q.out ∈ m.V.G}) := hV.frames.mul_right (b := fun _ => q.1.out) (.of_forall fun _ => q.2)
  have key (q) := Shtuka.HasCross.cross (j := j) (Δ := Δ) hV (fr q) hx (fun i => div_pos (pos i) (rank_pos m))
    S.modulus (S.state_β _ τ) ((lβ _).low _ _ S.modulus (S.t_le τ)) hp
    (S.size_x.moderate.of_le (((hx.toLarge.ge 1).and hy).mono fun i ⟨h, hy⟩ => by
      rw [hy, abs_of_pos (pp i), ← e]; exact le_mul_of_one_le_right (pp i).le h)) hΔ
  filter_upwards [eventually_all.2 key] with ω key d
  obtain ⟨q, hq⟩ := (Ultrafilter.eventually_exists_iff (f := I.𝒰)
    (P := fun (q : GalQ ⧸ N) i => (W.frob (ω i) ^ j i)⁻¹ * q.out ∈ N)).1
    (.of_forall fun i => ⟨(W.frob (ω i) ^ j i : GalQ), QuotientGroup.eq.1 (by simp)⟩)
  have mem : q.out ∈ m.V.G := by
    obtain ⟨i, a, b⟩ := (hq.and d).exists
    simpa using mul_mem (pow_mem b (j i)) (m.V.ker_le _ a)
  obtain ⟨c, g, hg⟩ := (fr ⟨q, mem⟩).exists_frame
  have sp := (HeightedPlaceSystem.HasShtukas.facts hV pos (lβ _)).spread c g x' (fun i => s i / y i / Module.finrank ℤ_[2] m.O)
    (hg.mono fun _ h => h.1) hx ((Index.HasSize.const (inv_pos.2 (rank_pos m))).cast
      (fun i => (div_div_cancel_left' (pos i).ne').symm) rfl)
    _ _ S.modulus (S.t_le τ)
  refine (Shtuka.mor_move_iff _ _ (fun i => Res.congr (S.n i) (TensorProduct.rid ℤ_[2] m.O)) _ _ _ ?_).2 <|
    (key ⟨q, mem⟩ d).congr (.trans (.of_eq ?_) ((W.generic_finer _).same sp)) (.of_eq ?_)
  · intro i
    refine Res.mk_surjective.forall.2 fun z => ?_
    obtain ⟨z, rfl⟩ := (TensorProduct.rid ℤ_[2] m.O).symm.surjective z
    simp only [Res.congr_apply, Res.map_mk]
    simp [-LinearMap.pow_mulRight]
  · exact hg.mono fun i h => by simp only [Shtuka.spreadFlag, h.2, β]
  · refine (hq.and hy).mono fun i ⟨h, hy⟩ => ?_
    simp only [Shtuka.spreadFlag, hy, e, ← mul_div_assoc, mul_div_cancel_left₀ _ (pp i).ne']
    congr 1
    ext σ
    change σ * _ * _ ∈ m.V.frame ↔ _
    rw [mul_assoc]
    exact ⟨fun k => by simpa [mul_assoc] using m.V.stable_frame.right _ k _ (inv_mem h), fun k => m.V.stable_frame.right _ k _ h⟩

theorem cross {j : I → ℕ} {x' : I → ℝ} (hx : I.Admissible x') (e : ∀ i, (S.p : ℝ) ^ j i * x' i = S.x i) (hs : ∀ i, 0 < s i)
    (hΔ : ∀ k : ℕ, ∀ᶠ i in I.𝒰, Δ i * I.U i ^ k ≤ s i / S.p ^ j i) (τ : ℝ) : S.flags.At S.p fun ω =>
    (W.fibre I ω Δ).Mor (S.box (Shtuka.Z W (fun _ => m.V) fun i => s i / S.p ^ j i) τ) (S.wide s τ) (S.right ω j) :=
  S.cross' S.good (fun _ => pow_pos (Nat.cast_pos.2 S.prime.pos) _) (.of_forall fun _ => rfl) hx e hs hΔ τ

theorem N_rescaledSpreadFlag_eq_map {j : I → ℕ} (hs : ∀ i, 0 < s i) (hδ : ∀ i, 0 < δ i) (d : Shtuka.DegOne W (fun _ => m.V) ω) (h : 0 ≤ τ)
    (le : τ ≤ 100 * S.top) (k : φ.Mor (S.box (Shtuka.Z W (fun _ => m.V) δ) τ) (S.wide s τ) (S.right ω j)) :
    φ.N (S.RescaledSpreadFlag s τ) = (φ.N (S.Z δ τ)).map (φ.hom (S.right ω j)) := by
  have a := S.state_Z hδ φ τ
  have b := S.state_rescaledSpreadFlag hs φ τ
  refine ((a.def_N.map _).eq_of_dim_le b.def_N (AddSubgroup.map_le_iff_le_comap.2 ((a.mor_iff b).1 (k.smul _))) ?_).symm
  rw [(a.def_N.dim_map_eq_iff _).2 fun y _ z => S.right_injective d j (z.trans (map_zero _).symm),
    S.dim_N_rescaledSpreadFlag hs φ h le, S.dim_Z hδ φ h le]

theorem box_wide (hs : ∀ i, 0 < s i) (h0 : 0 ≤ τ) (le : τ ≤ 100 * S.top) : ∃ D, (W.generic I).Box (S.wide s τ) D := by
  have hV := m.small I
  have big : Shtuka.Large (I := I) fun i => (S.p : ℝ) ^ S.j₀ i := fun k =>
    (((Index.hasSize_U (I := I)).pow₀ k).lt S.size_pow (Nat.cast_pos.2 (by have := S.twelve_le; omega))).mono fun _ => le_of_lt
  obtain ⟨_, v, fr, hv⟩ := hV.exists_frame_primes big .empty
  let l : Fin (Module.finrank ℤ_[2] m.O) := ⟨0, hV.rank_pos⟩
  have win := (hv l).mono fun _ h => h.1
  have hp := Shtuka.window_good (V := fun _ => m.V) win S.size_pow.moderate
  let y i : ℝ := max (v l i).p 1
  have pp (i) : 0 < y i := lt_max_of_lt_right one_pos
  have hy : ∀ᶠ i in I.𝒰, y i = (v l i).p := hp.prime.mono fun i h => max_eq_left (Nat.one_le_cast.2 h.pos)
  have hx : I.Admissible fun i => S.x i / y i := by
    refine ⟨S.admissible.negligible.of_le ?_, (S.admissible.toLarge.div_poly (.const (Real.exp (1 / 2)))
      (.of_forall fun _ => Real.exp_pos _)).mono ?_⟩ <;> filter_upwards [win, hy] with i w e <;>
      obtain ⟨-, -, lo, hi⟩ := Galois.mem_window.1 w <;> rw [← e] at lo hi <;> have := pp i
    · rw [abs_of_nonneg (by positivity), div_le_iff₀' this, x]; push_cast; gcongr
    · rw [div_le_div_iff₀ (Real.exp_pos _) this, x]; push_cast
      linarith [mul_le_mul_of_nonneg_left hi (S.x₀ i).cast_nonneg]
  have pos (i) := div_pos (hs i) (pp i)
  obtain ⟨ω, ⟨σ, an⟩, k⟩ := ((Speed.frequently_anchored W hV hp (fr.mono fun _ h => h.mem l)).and_eventually
    (S.cross' (j := fun _ => 1) (Δ := 0) hp pp (hy.mono fun _ h => by rw [h, pow_one]) hx (fun i => mul_div_cancel₀ _ (pp i).ne') hs
      (fun _ => .of_forall fun i => by simpa using (pos i).le) τ)).exists
  have g := Speed.anchored_good an
  have k := k g.degOne
  have b := ((zFacts W I m).lattice 0 pos g).box _ _ S.modulus (S.t_le τ)
  have ex (i) : ∃ u : m.Oˣ, W.frob (ω i) ∈ m.V.G → u = m.V.ρ (W.frob (ω i)) := by
    by_cases h : W.frob (ω i) ∈ m.V.G
    exacts [⟨(m.V.isUnit h).unit, fun _ => rfl⟩, ⟨1, fun k => (h k).elim⟩]
  choose u hu using ex
  let e i := Res.congr (S.n i) ((u i).mulRightLinearEquiv ℤ_[2])
  have he : ∀ᶠ i in I.𝒰, S.right ω (fun _ => 1) i = (e i).toAddMonoidHom := Eventually.mono g.degOne fun i d =>
    Res.hom_ext fun x => by simp only [right, pow_one, ← hu i d]; rfl
  have st := S.state_wide hs (W.fibre I ω 0) τ
  have back : (W.fibre I ω 0).Mor (S.wide s τ) (S.box (Shtuka.Z W (fun _ => m.V) fun i => s i / y i) τ)
      fun i => (e i).symm.toAddMonoidHom := by
    refine (mor_smul_iff (inv_pos.2 (rank_pos m))).1 (((S.state_rescaledSpreadFlag hs _ τ).mor_iff (S.state_Z pos _ τ)).2 fun x hx => ?_)
    obtain ⟨z, hz, rfl⟩ := (S.N_rescaledSpreadFlag_eq_map hs pos g.degOne h0 le k).le hx
    rwa [hom_congr he, hom_hom, hom_ext (f' := fun _ => .id _) fun i => (e i).symm_apply_apply, hom_id]
  exact ⟨_, (W.generic_finer _).box (S.state_wide hs _ τ) <| (b.move e).congr <| Mor.same
    (((k.of_eq he).comp (b.toState.move_mor e) (b.toState.move e) b.toState st).of_eq
      (.of_forall fun i => AddMonoidHom.ext (e i).apply_symm_apply))
    (((b.toState.mor_move e).comp back st b.toState (b.toState.move e)).of_eq
      (.of_forall fun i => AddMonoidHom.ext (e i).apply_symm_apply)) (b.toState.move e) st⟩

theorem cross_zero (hs : ∀ i, 0 < s i) (τ : ℝ) : S.flags.At S.p fun ω =>
    (W.fibre I ω 0).Mor (S.box (Shtuka.Z W (fun _ => m.V) fun i => s i / S.p ^ S.j₀ i) τ) (S.wide s τ) (S.right ω S.j₀) :=
  S.cross S.admissible (by simp [x]) hs (fun k => .of_forall fun i => by have := hs i; simp; positivity) τ

theorem exists_cross {b : I → ℝ} (h : I.Negligible b) : ∃ j : I → ℕ, I.HasSize (fun i => S.x i / (S.p : ℝ) ^ j i) 0 ∧
    ∀ {s Δ : I → ℝ} {τ : ℝ}, (∀ i, 0 < s i) → (∀ i, Δ i * S.x i / s i ≤ b i) → 0 ≤ τ → τ ≤ 100 * S.top →
    S.flags.At S.p fun ω => (W.fibre I ω Δ).N (S.RescaledSpreadFlag s τ) =
      ((W.fibre I ω Δ).N (S.Z (fun i => s i / S.p ^ j i) τ)).map ((W.fibre I ω Δ).hom (S.right ω j)) := by
  have p1 : (1 : ℝ) < S.p := Nat.one_lt_cast.2 S.prime.one_lt
  choose k lo hi using fun i => exists_nat_pow_near (x := |b i| + 1) (by simp) p1
  have ng : I.Negligible fun i => (S.p : ℝ) ^ (k i + 1) := ((h.abs.add (.const 1)).const_mul S.p).of_le <| .of_forall fun i => by
    rw [abs_of_pos (by positivity), pow_succ']; gcongr; exact lo i
  let j i := S.j₀ i - (k i + 1)
  have adm : I.Admissible fun i => (S.p : ℝ) ^ (S.j₀ i - j i) * S.x₀ i := S.admissible.mul_left
    (ng.of_le (.of_forall fun i => by rw [abs_of_pos (by positivity)]; exact pow_le_pow_right₀ p1.le (by simp only [j]; omega)))
    (.of_forall fun i => one_le_pow₀ p1.le)
  have e (i) : (S.p : ℝ) ^ j i * ((S.p : ℝ) ^ (S.j₀ i - j i) * S.x₀ i) = S.x i := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.sub_le _ _)]; simp [x]
  refine ⟨j, adm.hasSize.cast (fun i => by rw [← e]; field_simp) rfl, fun {s Δ τ} hs le h0 h1 => ?_⟩
  refine Eventually.mono (S.cross (Δ := Δ) adm e hs (fun n => ?_) τ) fun ω k d =>
    S.N_rescaledSpreadFlag_eq_map hs (fun i => by have := hs i; positivity) d h0 h1 (k d)
  filter_upwards [S.admissible.large n, S.size_pow.gt_of_sizeLE ng (Nat.cast_pos.2 (by have := S.twelve_le; omega))] with i u lt
  have lt := (pow_lt_pow_iff_right₀ p1).1 ((le_abs_self _).trans_lt lt)
  have := hs i
  have := I.U_pos i
  have x0 : (0 : ℝ) < S.x₀ i := Nat.cast_pos.2 (S.odd i).pos
  have : Δ i * S.x i / s i ≤ (S.p : ℝ) ^ (S.j₀ i - j i) := by
    rw [show S.j₀ i - j i = k i + 1 by simp only [j]; omega]
    linarith [le i, hi i, le_abs_self (b i)]
  rw [div_le_iff₀ (hs i), ← le_div_iff₀ (Nat.cast_pos.2 (S.x_pos i))] at this
  refine (mul_le_mul this u (by positivity) (by positivity)).trans_eq ?_
  rw [← e]
  field_simp

theorem scale_pos (hs : ∀ i, 0 < s i) (j : I → ℕ) (i : I) : 0 < s i / (S.p : ℝ) ^ j i :=
  div_pos (hs i) (pow_pos (Nat.cast_pos.2 S.prime.pos) _)

theorem basic_same {τ : ℕ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (h : I.HasSize (s' / s) 0)
    (hΔ : I.Negligible (Δ * S.flags.x / s)) (le : τ ≤ 3 * S.top) :
    S.flags.At S.p fun ω => (W.fibre I ω Δ).N (S.flags.Zx s τ) ≤ (W.fibre I ω Δ).N (S.flags.Zx s' τ) := by
  have hΔ' : I.Negligible (Δ * S.flags.x / s') := (hΔ.mul h.inv₀.sizeLE).congr <| .of_forall fun i => by
    have := hs i; simp only [Pi.div_apply]; field_simp
  obtain ⟨j, -, k⟩ := S.exists_cross (hΔ.max hΔ')
  have le : (τ : ℝ) ≤ 100 * S.top := by norm_cast; omega
  filter_upwards [k (Δ := Δ) hs (fun i => le_max_left _ _) τ.cast_nonneg le,
    k (Δ := Δ) hs' (fun i => le_max_right _ _) τ.cast_nonneg le] with ω a b d
  refine ((a d).trans (.trans ?_ (b d).symm)).le
  rw [S.N_Z_congr (s' := fun i => s' i / S.p ^ j i) (S.scale_pos hs j) (h.cast (fun i => ?_) rfl)]
  exact (div_div_div_cancel_right₀ (pow_pos (Nat.cast_pos.2 S.prime.pos) _).ne' _ _).symm

theorem conj_zpow {g : I → GalQ} (hg : ∀ᶠ i in I.𝒰, g i ∈ m.V.G) {y} (h : φ.hom (S.flags.conj g) y = y) (k : I → ℤ) :
    φ.hom (S.flags.conj fun i => g i ^ k i) y = y := by
  have e (g) : φ.hom (S.flags.conj g) y = y ↔ φ.hom (fun i => S.flags.conj g i - .id _) y = 0 := by
    rw [hom_sub, hom_id, sub_eq_zero]
  refine (e _).2 (hom_eq_zero_of_ker (hg.mono fun i hg z hz => ?_) ((e _).1 h))
  have mul {a b} (ha : a ∈ m.V.G) (hb : b ∈ m.V.G) : Res.map (S.n i) (m.V.conj (a * b)) z =
      Res.map (S.n i) (m.V.conj a) (Res.map (S.n i) (m.V.conj b) z) := by
    obtain ⟨z, rfl⟩ := Res.mk_surjective z
    simp [m.V.map_mul _ ha _ hb, m.V.map_mul _ (inv_mem hb) _ (inv_mem ha), mul_assoc]
  have one : Res.map (S.n i) (m.V.conj 1) z = z := by
    obtain ⟨z, rfl⟩ := Res.mk_surjective z
    simp [m.V.map_one]
  let H : Subgroup GalQ :=
    { carrier := {a | a ∈ m.V.G ∧ Res.map (S.n i) (m.V.conj a) z = z}
      one_mem' := ⟨one_mem _, one⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [mul a.1 b.1, b.2, a.2]⟩
      inv_mem' := fun a => ⟨inv_mem a.1, by simpa only [inv_mul_cancel, one, a.2] using (mul (inv_mem a.1) a.1).symm⟩ }
  exact sub_eq_zero.2 (H.zpow_mem ⟨hg, sub_eq_zero.1 hz⟩ (k i)).2

theorem shifts (hs : ∀ i, 0 < s i) (g : Shtuka.GoodPlace W (fun _ => m.V) ω) (hp : ∀ᶠ i in I.𝒰, W.char (ω i) = S.p)
    (h : I.Negligible (Δ / s)) (j : I → ℕ) :
    (W.fibre I ω Δ).Bdd (Shtuka.Z W (fun _ => m.V) fun i => (S.p : ℝ) ^ j i * s i) (Shtuka.Z W (fun _ => m.V) s)
      (fun i => m.V.conj (W.frob (ω i) ^ j i)) 0 ∧
    (W.fibre I ω Δ).Bdd (Shtuka.Z W (fun _ => m.V) s) (Shtuka.Z W (fun _ => m.V) fun i => (S.p : ℝ) ^ j i * s i)
      (fun i => m.V.conj (W.frob (ω i) ^ j i)⁻¹) 0 := by
  have k := (zFacts W I m).frob j hs g h
  have e : Shtuka.Equal (W.fibre I ω Δ) (Shtuka.Z W (fun _ => m.V) fun i => (W.char (ω i) : ℝ) ^ j i * s i)
    (Shtuka.Z W (fun _ => m.V) fun i => (S.p : ℝ) ^ j i * s i) := fun _ _ _ _ => .of_eq (hp.mono fun i e => by simp only [Shtuka.Z, e])
  exact ⟨e.congr (.refl _) k.1, (Shtuka.Equal.refl _).congr e k.2⟩

theorem exists_shift (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) : ∃ k k' : I → ℕ,
    I.HasSize ((fun i => (S.p : ℝ) ^ k' i * s' i) / fun i => (S.p : ℝ) ^ k i * s i) 0 := by
  have p1 : (1 : ℝ) < S.p := Nat.one_lt_cast.2 S.prime.one_lt
  choose k' big using fun i => pow_unbounded_of_one_lt (s i / s' i) p1
  choose k lo hi using fun i => exists_nat_pow_near (x := (S.p : ℝ) ^ k' i * s' i / s i)
    ((one_le_div (hs i)).2 ((div_lt_iff₀ (hs' i)).1 (big i)).le) p1
  refine ⟨k, k', ?_⟩
  have q (i) : ((fun i => (S.p : ℝ) ^ k' i * s' i) / fun i => (S.p : ℝ) ^ k i * s i) i =
      (S.p : ℝ) ^ k' i * s' i / s i / S.p ^ k i := by simp only [Pi.div_apply]; ring
  have one (i) := (one_le_div (by positivity)).2 (lo i)
  refine Index.Negligible.hasSize ((Index.SizeLE.const S.p).of_le (.of_forall fun i => ?_)) (.of_forall fun i => q i ▸ one i)
  rw [q, abs_of_pos (one_pos.trans_le (one i)), div_le_iff₀ (by positivity), ← pow_succ']
  exact (hi i).le

theorem fixed_Z (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (g : Shtuka.GoodPlace W (fun _ => m.V) ω)
    (hp : ∀ᶠ i in I.𝒰, W.char (ω i) = S.p) (h : I.Negligible (Δ / s))
    (h' : I.Negligible (Δ / s')) (h0 : 0 ≤ τ) (le : τ ≤ 100 * S.top) {y} (hy : y ∈ (W.fibre I ω Δ).N (S.Z s τ))
    (fx : (W.fibre I ω Δ).hom (S.flags.conj fun i => W.frob (ω i)) y = y) : y ∈ (W.fibre I ω Δ).N (S.Z s' τ) := by
  obtain ⟨k, k', sz⟩ := S.exists_shift hs hs'
  have := S.prime.pos
  have pos {s : I → ℝ} (hs : ∀ i, 0 < s i) (k : I → ℕ) (i) : 0 < (S.p : ℝ) ^ k i * s i := by have := hs i; positivity
  have a := ((S.state_Z hs _ τ).mor_iff (S.state_Z (pos hs k) _ τ)).1
    ((S.mor_of_bdd (S.shifts hs g hp h k).2 h0 (τ' := τ) (by simp) (by simpa)).smul _) y hy
  have e := S.conj_zpow g.degOne fx fun i => -k i
  simp only [zpow_neg, zpow_natCast] at e
  erw [e] at a
  rw [S.N_Z_congr (pos hs k) (s' := fun i => (S.p : ℝ) ^ k' i * s' i)] at a
  · have b := ((S.state_Z (pos hs' k') _ τ).mor_iff (S.state_Z hs' _ τ)).1
      ((S.mor_of_bdd (S.shifts hs' g hp h' k').1 h0 (τ' := τ) (by simp) (by simpa)).smul _) y a
    have e := S.conj_zpow g.degOne fx fun i => k' i
    simp only [zpow_natCast] at e
    erw [e] at b
    exact b
  · exact sz

theorem basic_fixed {τ : ℕ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (hΔ : I.Negligible (Δ * S.flags.x / s))
    (hΔ' : I.Negligible (Δ * S.flags.x / s')) (le : τ ≤ 3 * S.top) : S.flags.At S.p fun ω => let φ := W.fibre I ω Δ
    ∀ y ∈ φ.N (S.flags.Zx s τ), φ.hom (S.flags.conj fun i => W.frob (ω i)) y = y → y ∈ φ.N (S.flags.Zx s' τ) := by
  obtain ⟨j, sz, k⟩ := S.exists_cross (hΔ.max hΔ')
  have le : (τ : ℝ) ≤ 100 * S.top := by norm_cast; omega
  have ng {s : I → ℝ} (h : I.Negligible (Δ * S.flags.x / s)) : I.Negligible (Δ / fun i => s i / S.p ^ j i) :=
    (h.mul sz.inv₀.sizeLE).congr <| .of_forall fun i => by
      have := S.x_pos i
      simp only [Pi.div_apply, Pi.mul_apply]; field_simp
  filter_upwards [k (Δ := Δ) hs (fun i => le_max_left _ _) τ.cast_nonneg le,
    k (Δ := Δ) hs' (fun i => le_max_right _ _) τ.cast_nonneg le, Shtuka.HoldsAtPlacesOverPrimeSequence.goodPlace W S.good] with ω a b g d
  intro φ y hy fx
  obtain ⟨z, hz, rfl⟩ := (a d).le hy
  refine (b d).ge ⟨z, S.fixed_Z (S.scale_pos hs j) (S.scale_pos hs' j) (g d).1 (g d).2 (ng hΔ) (ng hΔ') τ.cast_nonneg le hz ?_, rfl⟩
  refine S.right_injective d j (.trans ?_ fx)
  simp only [φ, hom_hom]
  refine DFunLike.congr_fun (hom_congr ?_) z
  refine Eventually.mono d fun i d => Res.hom_ext fun x => ?_
  have c : Commute (m.V.ρ (W.frob (ω i))⁻¹) (m.V.ρ (W.frob (ω i))) := by
    rw [commute_iff_eq, ← m.V.map_mul _ (inv_mem d) _ d, ← m.V.map_mul _ d _ (inv_mem d)]; simp
  simp only [Flags.conj, AddMonoidHom.comp_apply, Res.map_mk, GalRep.conj_apply, LinearMap.mulRight_apply, mul_assoc,
    (c.pow_right _).eq]

end ShtukaTheory.Positive.Setting
