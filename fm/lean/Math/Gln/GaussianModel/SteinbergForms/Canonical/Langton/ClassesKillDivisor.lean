import Gln.GaussianModel.SteinbergForms.Canonical.Langton.GeneralResolutions
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Finset Filter Topology
open Theory hiding h_tensor
open Lifting.Nets (window mem_window within)

variable {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {n V d : ℕ} {e : ℕ → ℝ}

theorem tiny_squeeze {f g : ℕ → ℝ} (a : Lifting.Tiny e f) (h : ∀ᶠ i in atTop, f i ≤ g i ∧ g i ≤ η i * e i) : Lifting.Tiny e g :=
  (Asymptotics.IsBigO.of_norm_eventuallyLE (h.mono fun _ h => (abs_le_max_abs_abs h.1 h.2).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))).trans_isLittleO
    (a.abs.add tiny_η.abs)

variable (K d) in
structure IsIdeal (Z : Set (Round.Part 𝔅.unit)) : Prop where
  join {p q} : p ∈ Z → q ∈ Z → p.join q ∈ Z
  deg {p} : p ∈ Z → ∀ x, p.X.deg x = 0
  small : ∃ p ∈ Z, ∃ C, ∀ t : ℕ, (K.tw 0 t).ρ (toMappingCone p.b) ≤ C * (t + 1) ^ d
  big : ∃ c > 0, ∀ p ∈ Z, ∃ᶠ t : ℕ in atTop, c ≤ (K.tw 0 t).ρ (toMappingCone p.b) / t ^ d

theorem IsIdeal.exists_regular {Z} (I : IsIdeal K d Z) (cells : K.Cells) (dim : K.Dim (d + 2))
    (van : ∀ {F : Cx 𝔅} {j w}, (∀ x, F.deg x ≠ j) → (∀ x s, 0 < w s + 𝔅.width (F.line x) s) → (K.twist j w).h F ≤ 0)
    (R : ℕ → ℕ+ → Round.Part 𝔅.unit) (mem : ∀ i T, R i T ∈ Z) {a : ℕ} (alive : ∀ i T, IsAdmissibleLevel₅ (R i T).X ((a + 1 : ℕ) * T)) (c : ℕ) :
    ∃ μ > 0, ∃ (T : ℕ → ℕ+) (b : ℕ) (F : ℕ → Cx 𝔅) (g : ∀ i, 𝔅.unit ⟶ F i), (∀ i, Null ((R i (T i)).b ≫ g i)) ∧
      (∀ i (w : Fin 2 → ℝ), (∀ s, b * T i ≤ w s) → (K.twist 0 w).h (F i) ≤ (K.twist 0 w).ρ (g i)) ∧ ∀ k ≥ b,
        Lifting.Tiny (T · ^ d) (fun i => (K.tw 0 (k * T i)).h (F i) - μ * k ^ d * T i ^ d) ∧
          ∀ j : ℤ, j ≠ 0 → j ≠ -1 - c → Lifting.Tiny (T · ^ d) fun i => (K.tw j (k * T i)).h (F i) := by
  have up {F : Cx 𝔅} {t} (a : IsAdmissibleLevel₅ F t) (l : ∀ x, F.deg x ≤ 0) : Up (K.tw 0 t) F := fun j _ u v => by
    rw [tw_tw]; exact van (fun x => by have := l x; omega) (a.mono (le_add_of_nonneg_right v))
  obtain ⟨z, nil⟩ := dim.exists zero_le_one
  obtain ⟨o, m, C, small⟩ := I.small
  obtain ⟨γ, pos, big⟩ := I.big
  choose t born using @exists_isAdmissibleLevel 𝔅
  obtain ⟨t₀, l₁, l₂⟩ := exists_ge_ge (t (cone o.b)) (t o.X)
  have u := up ((born (cone o.b)).mono (Nat.cast_le.2 l₁)) (by simp [I.deg m])
  have low := dimension_le (nil.tw ..) u (C := C * (t₀ + 1) ^ d) fun s => by
    have : 0 ≤ C := by simpa using (nonneg ..).trans (small 0)
    grw [tw_tw, ← Nat.cast_add, add_zero, (up ((born _).mono (by gcongr; omega)) (I.deg m · |>.le)).cone, small, mul_assoc, ← mul_pow]; gcongr; norm_cast; nlinarith only
  obtain ⟨μ, pos, h⟩ := exists_growth (z := z) (S := Round.Part.map (toMappingCone o.b) '' Z) (e := d) ⟨_, o, m, rfl⟩ u (fun s l => by simpa [l] using low (s - t₀))
    (Set.forall_mem_image.2 fun p m => ⟨_, up (born _) (I.deg m · |>.le)⟩) pos <| Set.forall_mem_image.2 fun p k => (big _ (I.join m k)).mono fun s l => by
      grw [l]; gcongr; generalize K.tw 0 s = L
      linarith [L.exact (exact_cokernel₂ (o.join p).b), o.ρ_join p L, L.exact (exact_cokernel₂ o.b), L.le_target (toMappingCone o.b), L.exact (exact_cokernel₂ (p.b ≫ toMappingCone o.b))]
  have (i : ℕ) := Set.exists_mem_image.1 (h i _ (η_pos i))
  choose p k h using this
  choose T l h using fun i => ((eventually_gt_atTop (t₀ + t (p i).X)).and (h i)).exists
  lift T to ℕ → ℕ+ using (l · |>.pos)
  let q i := ((p i).join (R i (T i))).map (toMappingCone o.b)
  have le (i) {s} (v : s ≤ t₀ + t (p i).X) : (s : ℝ) ≤ (a + 1 : ℕ) * T i := by have := l i; norm_cast; nlinarith only [v, this]
  have A i : IsAdmissibleLevel₅ (q i).X ((a + 1 : ℕ) * T i) := Sum.rec ((born _).mono (le i (by simp))) (alive i _)
  have D i := I.deg (I.join (k i) (mem i (T i)))
  let f r (k i : ℕ) := ((cuts K (power z (T i)) r).tw 0 (k * T i)).h (cone (q i).b) - μ * (fwdDiff 1)^[r] (· ^ d) (k : ℝ) * T i ^ d
  replace h (r s) (v : a < s) : ∀ᶠ i in atTop, -1 * (η i * T i ^ d) ≤ f 0 s i ∧ f r s i ≤ η i * T i ^ d := (eventually_ge_atTop (r + s)).mono fun i _ => by
    have := h i (s, r) (by simp; omega) (q i) ⟨_, I.join (k i) (mem ..), rfl⟩ ⟨Cx.lift (𝟙 _) 0, by simp [q, ← Category.assoc]⟩
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at this
    have x := ((up ((A i).mono (u := s * T i) (by gcongr; exact v)) (D i · |>.le)).cuts (power z (T i)) (by simp) r).cone (q i).b
    rw [cuts_tw] at x; dsimp only [f, cuts, Function.iterate_zero, id]; constructor <;> linarith [(K.tw 0 (s * T i)).le_target (toMappingCone (q i).b)]
  have step (r s i : ℕ) : ((cuts K (power z (T i)) r).tw 0 (s * T i)).nullity (𝟙 (cone (q i).b)) (power z (T i)) ≤ f (r + 1) s i - (f r (s + 1) i - f r s i) := by
    dsimp only [f]; grw [cuts, ← tw_cut, h_cut, ← nullity_nonneg (tw _ 1 _), Function.iterate_succ_apply', fwdDiff]; simp [nullity, corank, add_mul]; linarith
  have tiny (r s) (v : a < s) : Lifting.Tiny (T · ^ d) (f r s) := by
    induction r generalizing s with
    | zero => exact tiny_squeeze (tiny_η.mul _) (h 0 s v)
    | succ r x => exact tiny_squeeze ((x (s + 1) (by omega)).sub (x s v)) ((h (r + 1) s v).mono fun i h => ⟨sub_nonneg.1 ((nullity_nonneg ..).trans (step ..)), h.2⟩)
  obtain ⟨b, F, v, -, keeps, -, flat⟩ := exists_diagonal (e := (T · ^ d)) (fun i => power z (T i)) (by simp) (fun i => Cuts.nil (Cuts.pow _) nil) cells (by simp) van
    (E := fun i => cone (q i).b) (fun i => Sum.rec ((born _).mono (le i (by omega))) (A i)) (fun i => Sum.rec (by simp [I.deg m]) fun x => .inr (congrArg (· - 1) (D i x)))
    (fun r s v => ((tiny _ _ v).sub ((tiny _ _ (by omega)).sub (tiny _ _ v))).of_le (fun _ => nullity_nonneg ..) (step r s)) c
  refine ⟨μ, pos, T, b ⊔ (a + 1), F, fun i => toMappingCone o.b ≫ toMappingCone (q i).b ≫ v i, fun i => ?_, fun i w x => ?_, fun s x =>
    ⟨(tiny 0 s (by omega)).congr fun i => congrArg (· - _) ?_, fun j y z => flat j y z s (by omega)⟩⟩
  · exact (null_desc (a := (p i).b) (by simpa [q] using null_comp (exact_cokernel₂ (q i).b).null (v i))).2
  · have y {A B : Cx 𝔅} (f : A ⟶ B) (u : IsAdmissibleLevel₅ A ((a + 1 : ℕ) * T i)) (v : ∀ x, A.deg x = 0) : (K.twist 0 w).h (cone f) ≤ (K.twist 0 w).ρ (toMappingCone f) := by
      grw [h_cone_le, ← twist_eq, van (by simp [v]) fun y s => u.mono (le_trans (by gcongr; omega) (x s)) y s, add_zero]
    linarith [y o.b ((born _).mono (le i (by omega))) (I.deg m), y (q i).b (A i) (D i), keeps i w fun s => le_trans (by gcongr; omega) (x s),
      sylvester (K.twist 0 w) (toMappingCone (q i).b) (v i), sylvester (K.twist 0 w) (toMappingCone o.b) (toMappingCone (q i).b ≫ v i)]
  · have := keeps i (fun _ => s * T i) fun _ => by gcongr; omega
    exact (this.2.trans (le_source ..)).antisymm (this.1.trans (le_target ..))

@[simps] def Scale.times (c : Scale) (T : ℕ+) : Scale := { c with step s := T * c.step s, pos s := mul_pos (by simp) (c.pos s) }
theorem Scale.d_times (c : Scale) (T a) : (c.times T).d a = (T : ℝ) • c.d a := funext fun _ => mul_left_comm ..

theorem exists_poly_limit {ι : Type} [Finite ι] (φ : ι → ((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ) (y : ι → ℝ) {G : ℕ → _} (m : ∀ i, G i ∈ polys n) (z : ∀ i, e i ≠ 0)
    (h : ∀ j, Lifting.Tiny e fun i => φ j (G i) - y j * e i) : ∃ G ∈ polys n, ∀ j, φ j G = y j :=
  (((polys n).map (.pi φ)).closed_of_finiteDimensional.mem_of_tendsto (b := atTop) (x := y) (tendsto_pi_nhds.2 fun j => by
    simpa [sub_div, z, inv_mul_eq_div] using (h j).tendsto_div_nhds_zero.add_const (y j))
    (.of_forall fun i => Submodule.mem_map_of_mem ((polys n).smul_mem (e i)⁻¹ (m i)))).imp fun _ => And.imp_right congrFun

theorem IsIdeal.exists_poly [NeZero n] {ι : Type} [Fintype ι] [o : Nonempty ι] {Z} (I : IsIdeal K d Z) (cells : K.Cells) (dim : K.Dim (d + 2)) {r : ℝ}
    {S : ∀ T : ℕ+, Sides 𝔅 (T * r)} {c : ι → Scale} {ν : ι → _} (Y : ∀ j T, Fibre K (S T) n V ((c j).times T) (ν j)) (small : ∀ j s, (V + 2) * (c j).step s ≤ r / 2)
    (w : ∀ j p, ν j p ∈ within _ V) (rows : ∀ T p (b : (S T).Row p), ⟨b.x⟩ ∈ Z) (Q : ℕ) : ∃ G ∈ polys n, (∃ μ > 0, ∃ t : ℕ, ∀ k ≤ Q, (G fun _ => k) = μ * (t + k) ^ d) ∧
      ∀ j, ∀ x ∈ window _ Q, (ν j (fun _ => true) - ν j fun _ => false) (fun a => G ((c j).d (x + a))) = 0 := by
  classical
  obtain ⟨o⟩ := o
  have pos : 0 < r := by linarith [small o 0, (c o).pos 0, mul_pos V.cast_add_one_pos ((c o).pos 0)]
  have (j : ι) : ∃ f, ∀ d ∈ window _ V, ∀ s, (c j).d d s < r / 2 ∧ (c j).d (f + d) s ∈ Set.Ioc (r / 2) r := ⟨fun k => ⌊r / 2 / (c j).step ((c j).swap.symm k)⌋₊ + 1, fun d m s => by
    have p := (c j).pos s; have a := (c j).d_nonneg d s; have b := Nat.cast_le (α := ℝ).2 (mem_window.1 m ((c j).swap s))
    have x := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (r / 2 / _)); have y := (le_div_iff₀ p).1 (Nat.floor_le (a := r / 2 / _) (by positivity))
    simp at a ⊢; and_intros <;> nlinarith only [p, a, b, x, y, small j s]⟩
  replace small j s : (c j).step s ≤ r / 4 := by nlinarith only [small j s, (c j).pos s, V.cast_nonneg (α := ℝ)]
  choose f width using this
  choose U C killed using fun j => exists_killed n V (f j)
  obtain ⟨P, le⟩ : ∃ P : ℕ, Q < P ∧ r ≤ P ∧ ∀ j, (Q + V + U j : ℕ) * (r / 4) ≤ P := ((eventually_gt_atTop _).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
    (eventually_all.2 fun _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _))).exists
  have box (j) {x a : Fin 2 → ℕ} {k} (u : x ∈ window _ Q) (v : a ∈ window _ k) (l : k ≤ V + U j) (s) : |(c j).d (x + a) s| ≤ P := by
    grw [abs_of_nonneg ((c j).d_nonneg ..), ← le.2.2 j, ← small j s]
    exact (c j).d_mono (b := fun _ => _) (fun s => by have := mem_window.1 u s; have := mem_window.1 v s; dsimp; omega) s
  choose R full using fun i T p => (S T).exists_full K ((univ ×ˢ Iic i ×ˢ window _ i).image fun q => (0, (T : ℝ) • ((fun _ => (q.2.1 : ℝ)) + (c q.1).d q.2.2))) p (η_pos i)
  obtain ⟨μ, μ₀, T, b, F, g, null, onto, tiny⟩ := I.exists_regular cells dim (Y o 1).vanishes (fun i T => .join ⟨(R i T false).x⟩ ⟨(R i T true).x⟩)
    (fun _ _ => I.join (rows ..) (rows ..)) (a := P) (fun i T x s => by
      have := (abs_le.1 (((S T).abs_le s).trans (mul_le_mul_of_nonneg_left le.2.1 (by simp)))).1
      cases x <;> simp [(R ..).pure.width] <;> linarith [show (0 : ℝ) < T by simp]) (n + 2 + (d + 2))
  obtain ⟨t, ht⟩ : ∃ t, t = b + (4 * d + 10) * P := ⟨_, rfl⟩
  obtain ⟨m, z, M, flat⟩ : ∃ m : ℕ → ℝ, (∀ i, 0 ≤ m i) ∧ Lifting.Tiny (T · ^ d) m ∧ ∀ i, Flat (K.tw 0 (T i * t)) (F i) (n + 2) (2 * (T i * P)) (m i) := by
    let m i := ∑ p ∈ ((Icc (-(n + d + 4) : ℤ) (n + d + 4)).erase 0) ×ˢ Iic (4 * d + 10), (K.tw p.1 ((b + p.2 * (2 * P) : ℕ) * T i)).h (F i)
    have z i : 0 ≤ m i := sum_nonneg (by simp)
    refine ⟨(3 ^ (d + 2) * m ·), fun i => mul_nonneg (by simp) (z i), .mul (.sum fun p h => have ⟨x, y⟩ := mem_erase.1 (mem_product.1 h).1
      (tiny _ (by simp)).2 _ x (by rw [mem_Icc] at y; omega)) _, fun i => flat (dim.tw _ _) (z i) fun j _ _ a _ => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ b : ℕ, a = b - (2 * d + 5) := ⟨(a + (2 * d + 5)).toNat, by omega⟩
    dsimp only [m]; grw [← single_le_sum (a := (j, a)) (by simp) (by simp; omega), tw_tw, zero_add]
    exact (congrArg (fun w => (K.tw j w).h (F i)) (by simp [ht]; ring)).le
  let H i (x : Fin 2 → ℝ) := (K.twist 0 ((T i : ℝ) • ((fun _ => (t : ℝ)) + x))).h (F i)
  obtain ⟨B, poly⟩ := Fibre.exists_poly' n (W := Icc (-1 : ℤ) 1 ×ˢ ({0} : Finset (Fin 2 → ℝ))) (k := 1) (Nat.cast_pos.2 le.1.pos)
    fun q m => by have := mem_Icc.1 (mem_product.1 m).1; omega
  have (i : ℕ) : ∃ G ∈ polys n, ∀ x : Fin 2 → ℝ, (∀ s, |x s| ≤ P) → |H i x - G x| ≤ B * m i := by
    have f : Flat (Y o 1).L ((Y o 1).emb.obj (F i ⊠ cell _ fun _ => T i * t)) (1 + n + 1) _ (m i) := fun j x y w z => by
      rw [Theory.h, Fibre.h_emb, h_cell]; simpa [tw, add_comm] using flat i j x (by omega) w z
    have := poly (Y o 1) (by simp) (fun q m => by simp [mem_singleton.1 (mem_product.1 m).2]) (adds_length (Y o 1).L) (z i) f
    simp only [probe_val, Theory.unit, h_cell, Fibre.h_emb] at this; simpa [H, add_comm, Pi.smul_def, Pi.add_def, mul_add] using this
  choose G mem near using this
  replace near (x l) := (M.mul B).of_abs_le (near · x l)
  suffices k : ∀ j, ∀ x ∈ window _ Q, Lifting.Tiny (T · ^ d) fun i => (ν j (fun _ => true) - ν j fun _ => false) fun a => H i ((c j).d (x + a)) by
    obtain ⟨G, m, h⟩ := exists_poly_limit (ι := Iic Q ⊕ ι × window (Fin 2) Q) (e := (T · ^ d)) (Sum.elim (fun k => .proj fun _ : Fin 2 => (k.1 : ℝ)) fun q =>
      (ν q.1 (fun _ => true) - ν q.1 fun _ => false) ∘ₗ .funLeft ℝ ℝ fun a => (c q.1).d (q.2 + a)) (Sum.elim (fun k => μ * (t + k.1) ^ d) 0) mem (by simp) <| by
        rintro (⟨k, l⟩ | ⟨j, x, l⟩)
        · exact ((tiny (t + k) (by omega)).1.sub (near (fun _ => k) (by simp at l ⊢; omega))).congr fun i => by simp [H, tw, Pi.add_def, Pi.smul_def, mul_comm]
        obtain ⟨C, h⟩ := exists_norm (ν := fun _ => _) fun _ => sub_mem (w j fun _ => true) (w j fun _ => false)
        refine ((k j x l).sub (((Lifting.Tiny.sum fun a v => (near _ (box j l v le_self_add)).abs).mul C).of_abs_le fun i => h default
          ((fun a => H i ((c j).d (x + a))) - fun a => G i ((c j).d (x + a))) _ fun a m => single_le_sum (f := fun a => |(H i - G i) ((c j).d (x + a))|) (by simp) m)).congr fun i => ?_
        rw [map_sub, sub_sub_cancel]; exact sub_eq_self.2 (zero_mul _)
    exact ⟨G, m, ⟨μ, μ₀, t, fun k l => h (.inl ⟨k, mem_Iic.2 l⟩)⟩, fun j x l => h (.inr (j, ⟨x, l⟩))⟩
  refine fun j x l => (Asymptotics.IsBigO.of_norm_eventuallyLE ((eventually_ge_atTop (t + (Q + U j))).mono fun i late => ?_)).trans_isLittleO ((M.add tiny_η).mul (C j))
  have T₁ : (1 : ℝ) ≤ T i := mod_cast (T i).2
  have b₁ : (b + P : ℝ) ≤ t := by norm_cast; nlinarith only [ht]
  have e : η i ≤ η i * T i ^ d := le_mul_of_one_le_right (η_pos i).le (one_le_pow₀ T₁)
  have := killed j (Y j (T i)) (fun a ha s => ?_) (x := (T i : ℝ) • ((fun _ => (t : ℝ)) + (c j).d x)) (m := m i + η i * T i ^ d) (g i) (by linarith [z i, η_pos i])
    (fun s => one_le_mul_of_one_le_of_one_le T₁ (le_add_of_le_of_nonneg (le_trans (show (1 : ℝ) ≤ b + P from mod_cast le_add_left le.1.pos) b₁) ((c j).d_nonneg ..)))
    (fun w l => onto i w fun s => by grw [← l s]; dsimp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Scale.times, smul_eq_mul]
                                     rw [← mul_sub, mul_comm]; gcongr; linarith [(c j).d_nonneg x s, small j s])
  · simp only [Scale.d_times, ← smul_add, add_assoc _ ((c j).d x), ← map_add] at this
    refine this (fun a v k y z => ?_) fun a v p b => ?_
    · have := flat i k y z ((T i : ℝ) • (c j).d (x + a)) fun s => by
        grw [Pi.smul_apply, smul_eq_mul, abs_mul, box j l v le_add_self, Nat.abs_cast]; exact le_mul_of_one_le_left (by positivity) one_le_two
      rw [tw, twist_twist, zero_add] at this; rw [smul_add]; exact this.trans (by linarith [η_pos i])
    grw [← z, ← e, zero_add, ← full i (T i) p (g i) (by cases p; exacts [(null_desc (null i)).1, (null_desc (null i)).2]) b,
      ← le_level K (mem_image_of_mem _ (mk_mem_product (mem_univ j) (mk_mem_product (mem_Iic.2 (by omega : t ≤ i))
        ((mem_window (a := x + a)).2 fun s => (add_le_add (mem_window.1 l s) (mem_window.1 v s)).trans (by omega))))), tw_zero]
  simp only [Scale.d_times, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  have := width j a ha s
  exact ⟨by gcongr; exact this.1, by gcongr; exact this.2.1, by grw [this.2.2]⟩

end SteinbergForms.Canonical.Langton
