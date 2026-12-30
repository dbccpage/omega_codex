import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.RoofAtLeg

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set ValuedField Cuts

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem Cuts.exists_roof_of_near_degree (b : 𝓛.HasBases) : Moderate fun η ζ => ∀ H > 0, ∀ z > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ i, ∀ a ∈ Icc 0 H, ∀ s : Bool → _,
    (∀ k, Plain (ζ * H) δ (Pi.single i a) (s k) ∧ ((s k).map (·.sizeIn i.rev)).sum ≤ ζ * H) → ∃ (Z R X : _) (_ : Roof 𝓛 H (2 * η) (fun k => prod S j (s k)) Z R),
      X = prod S j (s true) * (prod S j (s false) * Z) ∧ IsCutOf S j z (4 * H) (H / ζ) (fun k => (Pi.single i a : _ → ℝ) k + 5 * η * H) R X := by
  refine (𝓛.cuttable_mul_prod b).mono fun η ζ e0 e1 z0 ze cut H h0 z p => ?_
  have eh := mul_pos e0 h0; have zh := mul_le_mul_of_nonneg_right ze h0.le; have hh := mul_le_mul_of_nonneg_right e1 h0.le
  filter_upwards [cut H H ⟨h0, le_rfl⟩ _ le_rfl (z / 4) (by positivity), small (ε := z / 4), small eh] with δ cut ⟨d0, dz⟩ ⟨_, dh⟩ i a ⟨a0, a1⟩ s h
  obtain ⟨_, v⟩ := exists_exact (a := Pi.single i (H / ζ)) (half_pos d0) (Pi.single_nonneg.2 (by positivity))
  obtain ⟨-, V, -, v, -⟩ := v.exists_isBlock (S := S) (j := j) (ε := δ) (by linarith)
  obtain ⟨n, w, k⟩ : ∃ n : ℕ, n * (prod S j V).rank * (H / ζ) ∈ Icc (a - 2 * η * H) a ∧
      ∀ k, ∃ T, Under S j (z / 4) (fun _ => η * H / 4) T ∧ 𝓛.Cuttable (z / 4) η H n (T * prod S j (s k)) (prod S j V) := by
    obtain l | l := le_total a (η * H)
    · exact ⟨0, by simp [a0]; linarith, fun _ => ⟨1, (Under.of_degrees (δ := 0) .one).mono (by positivity) fun _ => by simp only [Pi.zero_apply]; positivity,
        𝓛.cuttable_zero h0 (by positivity) e0.le⟩⟩
    obtain ⟨n, w⟩ := exists_count S j v.toPlain (by positivity) (mul_nonneg (by linarith : 0 ≤ 1 - η) a0)
    exact ⟨n, ⟨by linear_combination w.1 + dh + η * a1, by linarith [w.2, mul_nonneg e0.le a0]⟩, fun k =>
      (cut i a ⟨l, a1⟩ _ V (h k).1 (h k).2 v).imp fun _ h => ⟨h.1, (h.2 n w.2).mono eh (by linarith) le_rfl⟩⟩
  choose T u cut using k
  have time : n * (prod S j V).rank ≤ 1 := le_of_mul_le_mul_right (w.2.trans (a1.trans (by simpa using le_div_self h0.le z0 (by linarith)))) (div_pos h0 z0)
  obtain ⟨R, ρ, k⟩ := exists_roof_one_direction (u · |>.over) h0 (by positivity) time cut
  refine ⟨_, R, _, ρ, rfl, _, i, V, n, ((Under.of_plain (h _).1 d0.le).mul ((Under.of_plain (h _).1 d0.le).mul ((u _).mul (u _)))).mono (by linarith) fun _ => le_rfl,
    v.mono (by linarith) (by linarith), time, k.mono (by linarith), ?_⟩
  simp only [forall_along i, single_rev, Pi.single_eq_same, mem_Icc]
  and_intros <;> linarith only [w.1, a0, a1, eh, zh, hh]

theorem Cuts.hull_mul_le_generic_count (b : 𝓛.HasBases) : Moderate fun η ζ => ∀ H > 0, ∀ q ≥ 0, η ≤ 1 / 8 → ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (a) (s : Bool → _),
    (∀ i, a i ∈ Icc 0 H) → (∀ k, Plain (ζ * H / 2) δ a (s k)) → ∃ (Z R : _) (_ : Roof 𝓛 H (4 * η) (fun k => prod S j (s k)) Z R),
      ∀ (O κ X) (b : Fin 2 → ℝ), IsUpperBaseAt S j {X * R} z O κ → Degrees S j (fun i => b i + η * H) X → (∀ i, b i ∈ Icc 0 H) →
        (1 - η) * ((a 0 + b 0) * (a 1 + b 1) * κ) ≤ (O * X * prod S j (s true)).hull (surface S j).const ((a 0 + b 0) * (a 1 + b 1) * κ) →
        (O * (X * R)).hull (surface S j).const (q ^ 2 * κ) / κ ≤ (a 0 + b 0) * (a 1 + b 1) + 68 * η * H ^ 2 + 10 * √η * H * q := by
  refine (exists_roof_of_near_degree b).mono fun η ζ e0 _ z0 _ oneDirectionalDecomposition H h0 q q0 e1 => ?_
  have eh := mul_pos e0 h0; have hh := mul_le_mul_of_nonneg_right e1 h0.le
  filter_upwards [eventually_hull_le S j (ε := η * H ^ 2) (p := 10 * √η * H) (4 * H) (13 * H ^ 2) (div_pos h0 z0) (by positivity) (by positivity) q0, small eh, small e0,
    small (ε := η * H ^ 2 / (q ^ 2 + 1))] with z bound ⟨p, zh⟩ ⟨_, ze⟩ ⟨_, zq⟩
  filter_upwards [oneDirectionalDecomposition H h0 z p] with δ oneDirectionalDecomposition a s m h
  choose t e h using fun k => (h k).directions
  choose Z R W ρ ew cut using fun i => oneDirectionalDecomposition i _ (m i) (t · i) fun k => ⟨(h k i).1.mono (by linarith), (h k i).2.trans (by linarith [mul_pos z0 h0])⟩
  obtain ⟨σ⟩ := (ρ 0).mul (ρ 1) h0
  simp only [← prod_add, ← e, show 2 * η + 2 * η = 4 * η by ring] at σ
  refine ⟨_, _, σ, fun O κ X b late x l full => ?_⟩
  obtain ⟨d, ⟨d0, dz⟩, D, k, up⟩ := late.upper
  replace up := up _ (Finset.mem_singleton_self _) (x.over.mul (σ.over h0 (by linarith))) z (by linarith)
  have c (i) : a i + b i ∈ Icc 0 (2 * H) := ⟨add_nonneg (m i).1 (l i).1, by linarith [(m i).2, (l i).2]⟩
  have v0 := mul_nonneg (c 0).1 (c 1).1
  have v1 := mul_le_mul (c 0).2 (c 1).2 (c 1).1 (by positivity)
  have k0 := late.pos
  have top : (a 0 + b 0) * (a 1 + b 1) + 66 * η * H ^ 2 ≤ 13 * H ^ 2 := by linear_combination v1 + 66 * H ^ 2 * e1 + 3 / 4 * sq_nonneg H
  have low := (mul_le_mul_of_nonneg_left full (by linarith)).trans ((σ.le_hull h0 (by linarith) (late.over.mul x.over) (by positivity)).trans
    (Sys.hull_mono (Λ' := ((a 0 + b 0) * (a 1 + b 1) + 66 * η * H ^ 2) * κ) (by positivity) (by gcongr; exact le_add_of_nonneg_right (by positivity))))
  rw [mul_assoc O, ← mul_assoc, ← mul_assoc, ← le_div_iff₀ k0] at low
  replace low := low.trans (up _ (by positivity))
  replace bound := bound _ R W _ _ z ⟨p, le_rfl⟩ _ ⟨by linarith only [v0, mul_pos eh h0], top⟩
    (fun i => ⟨cut i, ew i ▸ ((ρ i).rank_mem h0 (by linarith)).1⟩) (k.mul x) (fun i => by linarith [(l i).2])
    (le_trans (b := (a 0 + b 0 + 12 * η * H) * (a 1 + b 1 + 12 * η * H)) (mul_le_mul (by simp; linarith) (by simp; linarith) (by simp; linarith [(c 1).1]) (by linarith [(c 0).1]))
      (by linear_combination 12 * η * H * ((c 0).2 + (c 1).2) + 144 * η * H ^ 2 * e1)) (by
      rw [mul_assoc D, mul_pow, mul_pow, Real.sq_sqrt e0.le]
      linear_combination low + z * top + 13 * H ^ 2 * ze + 5 * η * v1 + 4 * η ^ 2 * v0 + H * eh.le)
  rw [mul_assoc D] at bound
  linarith only [bound, up _ (sq_nonneg q), (le_div_iff₀ (by positivity)).1 zq, p]

theorem Legs.hasRoofs (b : 𝓛.HasBases) : 𝓛.HasRoofs := by
  classical
  refine ((hull_mul_le_generic_count b).slack 2 1).step 3600 4 fun η ξ ζ e0 e1 x0 _ l z0 _ ⟨ζ', _, _, zx, zz, roof⟩ H h0 => ?_
  have xe : 400 * ξ ≤ η := by linarith [pow_le_of_le_one e0.le (by linarith) four_ne_zero]
  have zh : 2 * ζ * H ≤ ζ' * H := by gcongr; linarith
  filter_upwards [roof H h0 (3 * H / η) (by positivity) (by linarith)] with z roof
  filter_upwards [roof] with δ roof a s D t m h d
  obtain ⟨_, R, ρ, bound⟩ := roof a s m fun k => (h k).mono (by linarith)
  refine ⟨t.image (· * (D true * D false) * R), ((ρ.at_leg h0 (by linarith) (d · |>.over)).of_le (by linarith)).mono fun u leg X x dx T cT dT => ?_⟩
  obtain ⟨B, Q, Y, ⟨Z', o, hb⟩, cQ, dQ, far, y, rel⟩ := leg X x dx T cT dT
  refine ⟨B, Q, Y, ⟨Z', o, hb⟩, cQ, dQ, far, fun k => ⟨(y k).1, (y k).2.1, (y k).2.2.1, le_trans (by gcongr; linarith) (y k).2.2.2⟩,
    fun O κ late Z i b M dz bH hm sub bal => ?_⟩
  have k0 := late.pos
  have c (i) : a i + b i ∈ Icc 0 (2 * H) := ⟨add_nonneg (m i).1 (dz.nonneg i), by linarith [(m i).2, bH i]⟩
  have v0 := mul_nonneg (c 0).1 (c 1).1
  have v1 := mul_le_mul (c 0).2 (c 1).2 (c 1).1 (by positivity)
  replace bound := bound O κ _ b (late.mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ i)))
    ((dz.mul ((d _).mul (d _))).mono fun _ => by linear_combination zh + H * zx) (fun i => ⟨dz.nonneg i, bH i⟩) <| by
    obtain ⟨v, _, l, e⟩ := x true
    have n := (hm.mul ⟨v, e ▸ l.mul (𝓛.isLattice_plain u _)⟩ ((dT _).mono_left sub)).lattice
    have r := ((late.over.mul dz.over).mul ((d true).over.mul (over_prod S j (s true)))).pos
    have k := (le_trans (bal true) (Samp.hullAt_le_hull ..)).trans (n.hull_le Huge.w_mem r)
    rw [n.mean_rank Huge.w_mem, ← mul_assoc (1 - ζ), mul_le_mul_iff_left₀ r] at k
    simp only [mul_assoc O, mul_assoc Z, mul_right_comm (D true)] at k ⊢
    grw [show ξ ≥ ζ by linarith, k]
    simpa only [mul_assoc, mul_comm (D false)] using Sys.hull_le_mul (surface S j).rich (late.over.mul (dz.over.mul ((d true).over.mul (over_prod S j (s true))))).source (d false).over
      (mul_nonneg v0 k0.le)
  obtain ⟨J, o, k⟩ := rel _ M (late.over.mul dz.over) hm sub ((3 * H / η) ^ 2 * κ) (by positivity)
  have r : 0 < (M * (X true * X false * B)).rank := mul_pos hm.valid.rank_pos (mul_pos (mul_pos (x _).1.rank_pos (x _).1.rank_pos) hb.valid.rank_pos)
  have : 10 * √ξ * H * (3 * H / η) ≤ η * H ^ 2 / 2 := by
    grw [(Real.sqrt_le_left (by positivity)).2 (by linarith : ξ ≤ (η ^ 2 / 60) ^ 2)]; exact le_of_eq (by field_simp; ring)
  replace bound := (div_le_iff₀ k0).1 (bound.trans (c := (a 0 + b 0) * (a 1 + b 1) + η * H ^ 2) (by linear_combination this + H ^ 2 / 2 * xe + 132 * H ^ 2 * x0.le))
  rw [mul_assoc Z, ← mul_assoc O] at bound
  replace k (v i) := (k v i).trans (mul_le_mul_of_nonneg_right bound r.le)
  refine ⟨J, o, fun v i => le_of_mul_le_mul_left (((le_add_of_nonneg_left (exc_nonneg ..)).trans (k v i)).trans ?_) (by positivity),
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (Weight.share_nonneg ..))).trans (k _ Huge.w_mem)⟩
  grw [v1]
  field_simp
  nlinarith only [e0, e1]

end RankTwoForms.Heights
