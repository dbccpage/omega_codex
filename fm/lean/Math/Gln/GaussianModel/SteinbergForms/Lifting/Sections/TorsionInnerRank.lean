import Gln.GaussianModel.SteinbergForms.Lifting.Sections.GeneratedPartFunctor
import Gln.GaussianModel.SteinbergForms.Lifting.Sections.FiltrationExactness

noncomputable section

namespace SteinbergForms.Lifting.Spread
open CategoryTheory Limits RamanujanBound Degrees Finset Scheme Sector Sector.Line poly
open BigLength (finite)
open SteinbergRankThree.Bundles.Curves (Rank)

abbrev pullRank {P Q : Type*} [Category* P] [Preadditive P] [Category* Q] [Preadditive Q] {p : P → Prop} {q : Q → Prop} (ρ : Rank q) (F : P ⥤ Q) [F.Additive]
    (h : ∀ {X}, p X → q (F.obj X)) : Rank p where
  rk u := ρ.rk (F.map u)
  rk_zero a b := by simpa using ρ.rk_zero (h a) (h b)
  comp_le_left a b c _ _ := by simpa using ρ.comp_le_left (h a) (h b) (h c) ..
  comp_le_right a b c _ _ := by simpa using ρ.comp_le_right (h a) (h b) (h c) ..
  add_le a b _ _ := by simpa using ρ.add_le (h a) (h b) ..
  triangular {_ _ _ _ x y} a b c d s t u z := by
    simpa using! ρ.triangular (b := F.mapBinaryBicone x) (c := F.mapBinaryBicone y) (h a) (h b) (h c) (h d) (by simpa using! F.congr_map s)
      (by simpa using! F.congr_map t) (F.map u) (by simpa using! F.congr_map z)

variable {n q W H w : ℕ} [NeZero n] {Y : Scheme n} {large : W + n < H} {C : LenCat ℚ} (E : Enlargement C) (γ : Y.Cut q)

theorem ray_chain {k} {N P : ℕ → Y.nets.Mod C} {u : ∀ j, P j ⟶ N j} {v : ∀ j, N j ⟶ N (j + 1)} (h : ∀ j < k, Mod.IsShort (u j) (v j)) (a) :
    (∀ l, len ((ray H E (N 0) a).obj l) = len ((ray H E (N k) a).obj l) + ∑ j ∈ range k, len ((ray H E (P j) a).obj l)) ∧
      defect w (ray H E (N 0) a) ≤ defect w (ray H E (N k) a) + ∑ j ∈ range k, defect w (ray H E (P j) a) := by
  let f {N P : Y.nets.Mod C} (u : N ⟶ P) : ray H E N a ⟶ ray H E P a :=
    ⟨fun _ => (toFinite E).map (u.app _), fun m => ((Mod.mapFunctor _ (toFinite E)).map u).comm (Y.nets.grid.eval_hom H a m)⟩
  induction k with
  | zero => simp only [sum_range_zero, add_zero, le_rfl, implies_true, and_self]
  | succ k ih =>
    obtain ⟨p, q⟩ := ih fun j l => h j (by omega)
    have s : Mod.IsShort (f (u k)) (f (v k)) := fun _ => (h k (by simp)).map (toFinite E) _
    simp only [sum_range_succ]
    exact ⟨fun l => by linarith [p l, s.len_eq l], by linarith [(defect_short s w).2.1]⟩

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {S : Sector D (Grid.count (Fin 2) n H)} {K M B : ℝ} {c : ℕ → ℂ} {L : S.Line (finite E.R).FullSubcategory M} (h : L.Tight w K c)
  (R : ∀ N, L.Round (Grid.count (Fin 2) n H) ((generated Y large E).obj N))

include h in
theorem sum_cones (l : 2 * Grid.count (Fin 2) n H + 3 < w) (pos : 0 ≤ K) {k} {N P : ℕ → Y.nets.Mod C} {u : ∀ j, P j ⟶ N j} {v : ∀ j, N j ⟶ N (j + 1)}
    (s : ∀ j < k, Mod.IsShort (u j) (v j)) (a) {m : ℕ → ℝ} (e : ∀ j < k, ∃ (K : S.Obj _) (w : _ ⟶ K) (i : _),
      (Obj.IsShort i ((rounding (is_generated large E) R).map (v j)) ∧ K.Within (-(1 / 10)) (1 / 10) ∧
        w ≫ i = (rounding (is_generated large E) R).map (u j)) ∧ m j = coneMass S.σ (w.app (colour a))) :
    ∑ j ∈ range k, m j ≤ (2 * 10 ^ 14 * K + 3 * 10 ^ 13 * M ^ 4 * (Grid.count (Fin 2) n H + 1) ^ w) *
      (defect w (ray H E (N k) a) + ∑ j ∈ range k, defect w (ray H E (P j) a)) := by
  choose i d using exists_dense (Y := Y) large E a
  obtain ⟨p, q⟩ := ray_chain (H := H) (w := w) E s a
  have close N := h.round (R N) (is_generated large E N) (d N)
  have z : charge w c (ray H E (N 0) a) = charge w c (ray H E (N k) a) + ∑ j ∈ range k, charge w c (ray H E (P j) a) := by
    simp only [charge, p, Complex.ofReal_add, Complex.ofReal_sum, mul_add, mul_sum, sum_add_distrib, sum_comm (s := range w)]
  have err N := (abs_sub_le_iff.1 ((abs_len_sub_le _).trans ((d N).isoError_le (w := w) (a := Grid.count (Fin 2) n H + 3) (by omega)))).2
  have := (d (N 0)).mono (Grid.count (Fin 2) n H + 3)
  have sub := (len_le_of_mono ((i (N 0)).app (Grid.count (Fin 2) n H + 3))).trans_eq (p _)
  have sum := sum_le_sum (s := range k) fun j _ => err (P j)
  rw [sum_sub_distrib, ← mul_sum] at sum
  grw [sum_coneMass (is_generated large E) R (fun j l => have := (s j l).mono; have := (s j l).epi
      ⟨(s j l).zero, mono_generated .., epi_generated large E _, e j l⟩) (fun _ => close _) (close _) (z ▸ close _), ← mul_sum, q,
    show _ - _ - _ ≤ (Grid.count (Fin 2) n H + 1 : ℝ) ^ w * (defect w (ray H E (N k) a) + ∑ j ∈ range k, defect w (ray H E (P j) a)) by
      linear_combination sub + sum + err (N k)]
  linarith

include h in
theorem exists_rank (l : 2 * Grid.count (Fin 2) n H + 3 < w) (pos : 0 ≤ K) {x : Nets.window (Fin 2) W → ℝ} (big : 0 ≤ B) (bound : ∀ a, |x a| ≤ B / 2)
    (null : (cut large γ).Null fun X : S.Obj _ => ∑ a, x a * S.σ.proj 0 (X.obj (colour a))) : ∃ ρ : Rank fun N : Y.nets.Mod C => N.Torsion γ.ϖ,
      (∀ N : Y.nets.Mod C, N.Torsion γ.ϖ → ρ.size N ≤
        ∑ a : Nets.window (Fin 2) W, 4 * B * M * len ((ray H E N a).obj (Grid.count (Fin 2) n H + 1 + Grid.count (Fin 2) n H))) ∧
      (∀ (N : Y.nets.Mod C) p, N.Torsion γ.ϖ → N.Kills (γ.parts.ideal p) →
        |ρ.size N - ((if p then ∑ a, x a * along 0 (charge w c (ray H E N a)) else 0) + ∑ a : Nets.window (Fin 2) W, B * along (7 / 10) (charge w c (ray H E N a)))| ≤
          ∑ a : Nets.window (Fin 2) W, 2 * B * K * defect w (ray H E N a)) ∧
      ∀ {k} {N P : ℕ → Y.nets.Mod C} {u : ∀ j, P j ⟶ N j} {v : ∀ j, N j ⟶ N (j + 1)}, (N 0).Torsion γ.ϖ → (∀ j < k, Mod.IsShort (u j) (v j)) →
        ∑ j ∈ range k, (ρ.size (P j) + ρ.size (N j) + ρ.size (N (j + 1)) - 2 * (ρ.rk (u j) + ρ.rk (v j))) ≤
          18 * B * ∑ a : Nets.window (Fin 2) W, (2 * 10 ^ 14 * K + 3 * 10 ^ 13 * M ^ 4 * (Grid.count (Fin 2) n H + 1) ^ w) *
            (defect w (ray H E (N k) a) + ∑ j ∈ range k, defect w (ray H E (P j) a)) := by
  have R N := (L.nonempty_round (Grid.count (Fin 2) n H) (is_generated (Y := Y) large E N)).some
  obtain ⟨G, sum⟩ : ∃ G : Finset (Colour W), ∀ f : _ → ℝ, ∑ γ ∈ G, f γ = ∑ a, f (colour a) :=
    ⟨univ.map ⟨colour, fun _ _ e => Subtype.ext (funext fun k => Nat.cast_injective congr(($e).1 k))⟩, sum_map _ _⟩
  obtain ⟨ρ, ranks⟩ := null.exists_ranks (G := G) big fun X => by
    grw [sum, abs_sum_le_sum_abs, mul_sum]; gcongr; grw [abs_mul, bound, S.σ.abs_proj_le, S.σ.norm_Z_le]
  have zero {N α β s} (m : s ∈ (levels Y large).sec α β 0) (z : ∀ l, ((generated Y large E).obj N).act (α, l) (β, l) s = 0) : (R N).E.act α β s = 0 :=
    (R N).ext ((R N).within.1 β) (by rw [(R N).isMap.act (R N).within m, z, L.O.map_zero, zero_comp, comp_zero])
  have good {N : Y.nets.Mod C} (t : N.Torsion γ.ϖ) : Inner.Good (cut large γ).ϖ (R N).E :=
    ⟨(R N).within, t.imp fun k z => Obj.hom_ext fun α => zero (((cut large γ).ϖ ^ k).2.1 α) (torsion_generated large E γ z α)⟩
  let F := rounding (is_generated large E) R
  have size N : (pullRank ρ F good).size N = ρ.size (R N).E := congrArg ρ.rk (F.map_id N)
  refine ⟨pullRank ρ F good, fun N t => ?_, fun N p t k => ?_, fun {k N P u v} t s => ?_⟩
  · grw [size, ranks.size_le (good t), Obj.proj, sum, mul_sum]; refine sum_le_sum fun a _ => ?_
    choose i d using exists_dense (Y := Y) large E a
    obtain ⟨_, _, t, b⟩ := (R N).fibre (colour a)
    have := (d N).mono (Grid.count (Fin 2) n H); have w := (R N).within
    have l := (abs_proj_le_mass S.σ 0 _).2.trans ((L.mass_le _).trans (mul_le_mul_of_nonneg_left (len_le_of_mono ((i N).app (Grid.count (Fin 2) n H))) L.pos))
    grw [S.σ.proj_additive 0 t.isExt, ← S.σ.proj_nonneg ⟨(t.isExt.above₁ (L.between _).1 (w.1 _)).mono, b.mono⟩, zero_add] at l
    grw [(abs_proj_le_mass ..).2, mass_le_proj (θ := 0) ⟨w.1 _, w.2 _⟩, l]; exact le_of_eq (by ring)
  · obtain ⟨l, l'⟩ : (∀ θ a, |S.σ.proj θ ((R N).E.obj (colour a)) - along θ (charge w c (ray H E N a))| ≤ K * defect w (ray H E N a)) ∧
        ∀ a : Nets.window (Fin 2) W, 0 ≤ B * (K * defect w (ray H E N a)) :=
      ⟨fun θ a => have ⟨_, d⟩ := exists_dense large E a N
        (map_sub (along θ) .. ▸ abs_along_le θ _).trans (h.round (R N) (is_generated large E N) d).charge,
        fun _ => mul_nonneg big (mul_nonneg pos (defect_nonneg ..))⟩
    rw [size, ranks.side (p := p) (good t) fun _ _ _ m => zero ((cut large γ).mem m) (kills_generated large E γ k m), Obj.proj, sum, mul_sum, add_sub_add_comm]
    split <;> simp only [sub_self, zero_add, ← sum_sub_distrib, ← mul_sub, ← sum_add_distrib] <;>
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
    · grw [abs_add_le, abs_mul, abs_mul, bound, l, l, abs_of_nonneg big]; linarith [l' a]
    · grw [abs_mul, l, abs_of_nonneg big]; linarith [l' a]
  have mem (e : ℕ) a : γ.ϖ ^ e ∈ Y.nets.hom a a := e.rec (pow_zero γ.ϖ ▸ Y.nets.degrees.one_mem a) fun k h =>
    pow_succ γ.ϖ k ▸ Y.nets.degrees.mul_mem h (Forms.mem_hom γ.parts.ϖ_mem)
  have tor j (l : j ≤ k) : (N j).Torsion γ.ϖ := by
    induction j with
    | zero => exact t
    | succ j ih => have := (s j l).epi; exact (ih (by omega)).imp fun e z a => Mod.act_eq_zero_of_epi (v j) (mem e a) (z a)
  choose X f i ker using fun j (l : j < k) => have := (s j l).epi; exists_kernel (is_generated large E) R (s j l).zero (epi_generated large E _)
  grw [← sum_le_sum fun a _ => sum_cones E h R l pos s a (m := fun j => if l : j < k then coneMass S.σ ((f j l).app (colour a)) else 0)
    fun j l => ⟨_, _, _, ker j l, dite_eq_left l⟩, sum_comm, mul_sum]
  refine sum_le_sum fun j l => ?_
  rw [mem_range] at l
  have := (s j l).mono; obtain ⟨short, within, e⟩ := ker j l
  simp only [size, dite_eq_left l]
  rw [← sum fun γ => coneMass S.σ ((f j l).app γ), show (pullRank ρ F good).rk (u j) = _ from congrArg ρ.rk e.symm]
  exact ranks.exact _ short (good ((tor j l.le).imp fun e z a => Mod.act_eq_zero_of_mono (u j) (mem e a) (z a)))
    ⟨within, (short.torsion (within.fits (R _).within) (good (tor j l.le)).2).1⟩ (good (tor j l.le)) (good (tor _ l))
    fun _ _ => ⟨_, _, (IsTri.cone _).choose_spec.choose_spec, le_rfl⟩

end SteinbergForms.Lifting.Spread
