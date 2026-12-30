import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NearlyRegularModule
import Gln.GaussianModel.SteinbergForms.Lifting.Sections.InnerRank

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Real Finset Levels Sector Obj

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {r l : ℕ} {C : Type*} [Category* C] [Abelian C] [SemiLength C] {M δ : ℝ} {S : Sector D r} {L : S.Line C M} {J : Type}
  {A : Levels J r} {γ : J}

def coneMass (σ : Stability D) {X Y : D} (f : X ⟶ Y) : ℝ := σ.mass (IsTri.cone f).choose

theorem rk_le_proj {σ : Stability D} {Q : D} (h : σ.below (1 / 10) Q) (low : σ.mass (σ.lo (-(1 / 25)) Q) ≤ δ) : σ.rk mid Q ≤ σ.proj mid Q + δ := by
  rw [← σ.rk_hi (a := -(9 / 100)) Q, σ.rk_eq_proj (h.between_hi _).mono]
  linarith [σ.proj_additive mid (σ.isExt (-(9 / 100)) Q), (abs_proj_le_mass σ mid (σ.lo (-(9 / 100)) Q)).1,
    σ.monotone_mass_lo Q (show -(9 / 100) ≤ -(1 / 25) by norm_num)]

namespace Sector.Line

theorem Round.step {P N N' : A.Mod C} (X : L.Round l P) (R : L.Round l N) (g : Levels.Generated P) {u : P ⟶ N} {v : N ⟶ N'} (z : u ≫ v = 0)
    (_ : Mono (u.app (γ, l + 3))) (_ : ∀ a, Epi (v.app a)) {K : D} {w : _ ⟶ K} {i} (e : X.p γ ≫ w ≫ i = L.O.map (u.app _) ≫ R.p γ)
    (k : S.σ.Between (-(1 / 10)) (1 / 10) K) (low : S.σ.mass (S.σ.lo (-(1 / 25)) (X.E.obj γ)) ≤ δ) {T} {φ : _ ⟶ T} (q : IsQuot S.σ φ)
    (long : L.Long (net N γ) 3 l φ) : ∃ (T' : D) (ψ : _ ⟶ T'), IsQuot S.σ ψ ∧ L.Long (net N' γ) 3 l ψ ∧
      coneMass S.σ w ≤ 2 * (S.σ.proj 0 K - S.σ.proj 0 (X.E.obj γ)) + 3 * 10 ^ 13 * (S.σ.proj mid (X.E.obj γ) + S.σ.proj mid T' - S.σ.proj mid T + 2 * δ +
        M ^ 4 * (len (N.obj (γ, l + 3)) - len (P.obj (γ, l + 3)) - len (N'.obj (γ, l + 3)))) := by
  obtain ⟨t, et⟩ := R.high q.1.1 long
  obtain ⟨V, _, c⟩ := IsTri.cone (w ≫ i ≫ t)
  obtain ⟨T₁, f, q₁, zero, rk⟩ := q.kill c (X.within.2 γ)
  obtain ⟨_, n₁, _, n₂, _, n₃, -⟩ := long.comp f
  have a := q₁.1.1
  obtain ⟨T', -, ψ, -, q', long, le⟩ := exists_descend (δ := len (N.obj (γ, l + 3)) - len (P.obj (γ, l + 3)) - len (N'.obj (γ, l + 3)))
    (fun a => v.app (γ, a)) (net_app v γ) q₁ n₁ n₂ n₃ (u := u.app _) congr(($z).app _)
    (n₃.kills (net_app u γ _) (g _ _) (S.turns.above (S.turns.above a)) <| n₂.kills (net_app u γ _) (g _ _) (S.turns.above a) <|
      n₁.kills (net_app u γ _) (g _ _) a (by simpa [reassoc_of% e, ← et] using X.p γ ≫= zero)) (by linarith [rank_of_mono (u.app (γ, l + 3))])
  refine ⟨T', ψ, q', long, ?_⟩
  obtain ⟨_, d⟩ := (IsTri.cone w).choose_spec
  have pos := (S.σ.mass_nonneg _).trans low
  have := mass_lo_cone (δ := S.σ.proj mid (X.E.obj γ) + S.σ.rk mid V - S.σ.proj mid T + 2 * δ) d c k.1 q.1.1 (c.isExt.below₃ (X.within.2 γ) q.1.2)
    (by linarith [S.σ.rk_le₂ c.isExt mid, S.σ.rk_eq_proj (θ := mid) q.1.mono, rk_le_proj (X.within.2 γ) low]) (by linarith)
  have cut := S.σ.cuts (-(1 / 10) - 1 / 50) (IsTri.cone w).choose
  rw [coneMass]
  linarith [S.σ.mass_cuts cut, S.σ.proj_additive 0 cut.1, S.σ.proj_additive 0 d.isExt,
    mass_le_proj (θ := 0) ((d.isExt.below₃ (X.within.2 γ) k.2).between_hi (-(1 / 10) - 1 / 50)),
    (abs_proj_le_mass S.σ 0 (S.σ.lo (-(1 / 10) - 1 / 50) (IsTri.cone w).choose)).1]

def _root_.SteinbergForms.Lifting.along (θ : ℝ) : ℂ →ₗ[ℝ] ℝ := cos θ • Complex.reLm + sin θ • Complex.imLm

omit [IsTriangulated D] in
theorem _root_.SteinbergForms.Lifting.proj_eq_along (σ : Stability D) (θ X) : σ.proj θ X = along θ (σ.Z X) := rfl

theorem _root_.SteinbergForms.Lifting.abs_along_le (θ z) : |along θ z| ≤ ‖z‖ := by
  simpa [along, Complex.exp_re, Complex.exp_im, Complex.norm_exp] using Complex.abs_re_le_norm (Complex.exp (-θ * Complex.I) * z)

variable {B : Type*} [Category* B] [Preadditive B] {G : B ⥤ A.Mod C} (g : ∀ N, Levels.Generated (G.obj N)) (R : ∀ N, L.Round l (G.obj N))

@[reducible] def rounding : B ⥤ S.Obj A where
  obj N := (R N).E
  map u := ((R _).exists_map (g _) (R _) (G.map u)).choose
  map_id N := Obj.hom_ext fun γ => (R N).ext ((R N).within.1 γ) ((((R _).exists_map (g _) (R _) _).choose_spec γ).trans (by simp))
  map_comp {N _ P} _ _ := Obj.hom_ext fun γ => (R N).ext ((R P).within.1 γ) <| by
    have k {N P} (u : N ⟶ P) := ((R _).exists_map (g _) (R _) (G.map u)).choose_spec γ
    rw [k, Obj.comp_app, reassoc_of% k, k]; simp

@[reassoc] theorem p_rounding {N P} (u : N ⟶ P) (γ) : (R N).p γ ≫ ((rounding g R).map u).app γ = L.O.map ((G.map u).app _) ≫ (R P).p γ :=
  ((R _).exists_map (g _) (R _) (G.map u)).choose_spec γ

variable [G.Additive]

instance : (rounding g R).Additive := ⟨fun {N P _ _} => Obj.hom_ext fun γ => (R N).ext ((R P).within.1 γ) <| by
  rw [Obj.add_app, Preadditive.comp_add, p_rounding, p_rounding, p_rounding]; simp⟩

theorem exists_kernel {P N N' : B} {u : P ⟶ N} {v : N ⟶ N'} (z : u ≫ v = 0) (_ : ∀ a, Epi ((G.map v).app a)) :
    ∃ (K : S.Obj A) (w : _ ⟶ K) (i : _), IsShort i ((rounding g R).map v) ∧ K.Within (-(1 / 10)) (1 / 10) ∧ w ≫ i = (rounding g R).map u := by
  obtain ⟨K, i, c, k⟩ := exists_fibre (t := 1 / 10) ((rounding g R).map v) (R N').within fun γ _ _ c => by
    obtain ⟨_, _, d, b⟩ := (R N).fibre γ
    obtain ⟨_, _, d', b'⟩ := (R N').fibre γ
    obtain ⟨_, _, e⟩ := IsTri.cocone ((R N).p γ ≫ ((rounding g R).map v).app γ)
    obtain ⟨_, _, o, -⟩ := d.octahedral_cocone c e
    obtain ⟨_, _, o', -⟩ := (L.isTri ((G.map v).app (γ, l))).octahedral_cocone d' (p_rounding g R v γ ▸ e)
    exact ⟨c.isExt.above₁ ((R N).within.1 γ) ((R N').within.1 γ), o.isExt.below₃ b (o'.isExt.below₂ (L.between _).2.mono b')⟩
  obtain ⟨w, e⟩ := c.lift ((R P).within.fits (R N').within) ((rounding g R).map u) (by rw [← Functor.map_comp, z, Functor.map_zero])
  exact ⟨K, w, i, c, k, e⟩

theorem sum_coneMass {k} {N P : ℕ → B} {u : ∀ j, P j ⟶ N j} {v : ∀ j, N j ⟶ N (j + 1)} {m d : ℕ → ℝ} {z : ℕ → ℂ} {x δ₀}
    (h : ∀ j < k, u j ≫ v j = 0 ∧ Mono ((G.map (u j)).app (γ, l + 3)) ∧ (∀ a, Epi ((G.map (v j)).app a)) ∧ ∃ (K : S.Obj A) (w : _ ⟶ K) (i : _),
      (IsShort i ((rounding g R).map (v j)) ∧ K.Within (-(1 / 10)) (1 / 10) ∧ w ≫ i = (rounding g R).map (u j)) ∧ m j = coneMass S.σ (w.app γ))
    (piece : ∀ j, L.Close (net (G.obj (P j)) γ) l ((R (P j)).E.obj γ) (z j) (d j)) (last : L.Close (net (G.obj (N k)) γ) l ((R (N k)).E.obj γ) x δ)
    (first : L.Close (net (G.obj (N 0)) γ) l ((R (N 0)).E.obj γ) (x + ∑ j ∈ range k, z j) δ₀) :
    ∑ j ∈ range k, m j ≤ 10 ^ 14 * (δ₀ + δ + ∑ j ∈ range k, d j) + 3 * 10 ^ 13 * M ^ 4 *
      (len ((G.obj (N 0)).obj (γ, l + 3)) - len ((G.obj (N k)).obj (γ, l + 3)) - ∑ j ∈ range k, len ((G.obj (P j)).obj (γ, l + 3))) := by
  let Z N := S.σ.Z ((R N).E.obj γ)
  obtain ⟨T, φ, q, long, le⟩ : ∃ (T : D) (φ : _ ⟶ T), IsQuot S.σ φ ∧ L.Long (net (G.obj (N k)) γ) 3 l φ ∧ ∑ j ∈ range k, m j ≤
      2 * along 0 (Z (N 0) - Z (N k) - ∑ j ∈ range k, Z (P j)) + 3 * 10 ^ 13 * (along mid (∑ j ∈ range k, Z (P j) + S.σ.Z T - Z (N 0)) + δ₀ +
        2 * ∑ j ∈ range k, d j + M ^ 4 *
          (len ((G.obj (N 0)).obj (γ, l + 3)) - len ((G.obj (N k)).obj (γ, l + 3)) - ∑ j ∈ range k, len ((G.obj (P j)).obj (γ, l + 3)))) := by
    replace first := first.quot; clear last
    induction k with
    | zero => obtain ⟨T, φ, q, long, le⟩ := first; exact ⟨T, φ, q, long, by simp [proj_eq_along, Z] at le ⊢; linarith⟩
    | succ k ih =>
      obtain ⟨T, φ, q, long, le⟩ := ih fun j l => h j (by omega)
      obtain ⟨z, mono, epi, K, w, i, ⟨c, hk, e⟩, em⟩ := h k (by simp)
      obtain ⟨T, φ, q, long, le'⟩ := (R (P k)).step (R (N k)) (g _) (by rw [← G.map_comp, z, G.map_zero]) mono epi (w := w.app γ) (i := i.app γ)
        (by rw [← p_rounding g R, ← e]; rfl) ⟨hk.1 γ, hk.2 γ⟩ (piece k).low q long
      refine ⟨T, φ, q, long, ?_⟩
      have := S.σ.proj_additive 0 (c γ).isExt
      simp only [sum_range_succ, map_add, map_sub, proj_eq_along, Z] at le le' this ⊢
      linarith
  have top : S.σ.proj mid T ≤ S.σ.proj mid ((R (N k)).E.obj γ) + δ := by
    obtain ⟨t, rfl⟩ := (R (N k)).high q.1.1 long
    obtain ⟨_, _, c⟩ := IsTri.cocone t
    obtain ⟨_, _, d, b⟩ := (R (N k)).fibre γ
    obtain ⟨_, _, d', b'⟩ := q.2
    obtain ⟨_, _, o, -⟩ := d.octahedral_cocone c d'
    grw [← S.σ.rk_eq_proj q.1.mono, S.σ.rk_le₃ c.isExt, S.σ.rk_of_below (o.isExt.below₃ b b'), rk_le_proj ((R _).within.2 γ) last.low, zero_add]
  have sum θ : |along θ (Z (N 0) - Z (N k) - ∑ j ∈ range k, Z (P j))| ≤ δ₀ + δ + ∑ j ∈ range k, d j := by
    grw [abs_along_le, ← first.charge, ← last.charge, ← sum_le_sum fun j _ => (piece j).charge, ← norm_sum_le, ← norm_sub_le, ← norm_sub_le, sum_sub_distrib]
    exact (congrArg _ (by simp only [Z]; ring)).le
  have := (abs_le.1 (sum 0)).2; have := (abs_le.1 (sum mid)).1
  simp only [map_add, map_sub, proj_eq_along, Z] at *
  linarith [(norm_nonneg _).trans first.charge, (norm_nonneg _).trans last.charge, sum_nonneg (s := range k) fun j _ => (norm_nonneg _).trans (piece j).charge]

end Sector.Line
end SteinbergForms.Lifting
