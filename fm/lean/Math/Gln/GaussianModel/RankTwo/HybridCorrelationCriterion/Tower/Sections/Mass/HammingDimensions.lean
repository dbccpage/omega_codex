import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.HammingWords
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Factor.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Jets.IdealSections
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Schwarz

namespace RankTwoForms.Hybrid.RescaledLength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology SubsystemClass Nagata
variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {τ p : ℝ} {κ : ℕ → ℝ} {R t : ℕ}

theorem exists_frame {α : Type} [Countable α] {X : α → ℕ → Sys (Fun L.k)} (x : ∀ a, (fam L u).Over (X a)) (p : 0 < τ) :
    ∃ T κ, (fam L u).IsPad T κ (fun _ => τ) ∧ (fam L u).Swallows T κ ∧ (∀ i, (T i).Over L.S.V.const L.S.V.field) ∧
      ∀ a Λ, 0 ≤ Λ → (fam L u).hullIn (T * X a) κ Λ = (fam L u).hull (T * X a) Λ := by
  classical
  obtain ⟨e, he⟩ := exists_changes L.id u
  have id (Y) : e.sys Y = Y := by funext i; rw [he, up_apply, ← (Y i).sys_source, SitedFieldEmbedding.sysMap_sys]; simp
  obtain ⟨F, w, -⟩ := exists_pad x (a := fun _ => τ) fun _ => p
  obtain ⟨Z, z, s⟩ := exists_swallows (Over.one (𝓕 := fam L u))
  obtain ⟨O, κ, o, pos, ab, h⟩ := Jets.exists_base_map e (B := Option.elim' (F.sys * Z) fun _ : Unit => F.sys) (X := Option.elim' F.sys (F.sys * X ·))
    (Option.rec F.over fun j => F.over.mul (x j)) (Option.rec (F.over.mul z) fun _ => F.over)
  rw [id] at h
  obtain ⟨T, t, eq⟩ : ∃ T : ℕ → Sys _, (∀ i, (T i).Over L.S.V.const L.S.V.field) ∧ ∀ᶠ i in (fam L u).𝒰, (O * F.sys) i = T i :=
    ⟨fun i => if ((O * F.sys) i).Over L.S.V.const L.S.V.field then (O * F.sys) i else 1, fun i => by dsimp only; split_ifs with h; exacts [h, .one],
      Eventually.mono (o.even.over.mul F.over) fun _ h => (ite_eq_left h).symm⟩
  have pad : (fam L u).IsPad T κ fun _ => τ := by
    refine ⟨fun _ => p, pos, Box.congr (by simpa [w] using o.mul F.box) eq, ?_, fun ε h => ?_⟩
    · rw [← hullIn_congr eq (.of_forall fun _ => rfl)]
      exact (h none _ (by positivity)).trans ((F.box.hull_eq (by positivity)).trans (by rw [w, min_self]))
    · filter_upwards [ab (some ()) ε h, eq] with n h e using e ▸ h
  refine ⟨T, κ, pad, mul_one T ▸ s pad fun ε h => ?_, t, fun a Λ l => ?_⟩
  · filter_upwards [ab none ε h, eq] with n h e
    simpa only [Pi.mul_apply, ← e, one_mul, mul_assoc, Option.elim'_none] using h
  have y := F.over.mul (x a)
  have q : ∀ᶠ i in (fam L u).𝒰, (O * (F.sys * X a)) i = (T * X a) i := eq.mono fun i e => by simp [← e, mul_assoc]
  have : (fam L u).hull (O * (F.sys * X a)) Λ = (fam L u).hull (T * X a) Λ := iInf_congr fun _ => congrArg Filter.lim (Filter.map_congr (q.mono fun _ e => by simp only [e]))
  rw [← hullIn_congr q (.of_forall fun _ => rfl), ← this]
  refine (h (some a) Λ l).trans ?_
  rw [Option.elim'_some, mul_comm O, ← hullOver_univ y l, ← hullOver_univ (y.mul o.even.over) l, hullOver_mul_eq y o.even.rational (fun i _ => congrFun o.even.deg_eq i) l]

theorem dim_of_flat {Y : ℕ → SubsystemClass (Fun L.k)} {X} (o : L.OverSub Y) (s : Tendsto (fun i => (Y i).share) 𝒩 (𝓝 1)) (e : ∀ i, (Y i).sub = X i) (k : ∀ i, 0 < κ i)
    (x : (fam L u).Rational X) (v : (fam L u).vol ((fam L u).cls X) = p) (p0 : 0 < p) (full : p ≤ (fam L u).hull X p)
    (h : ∀ Λ, 0 ≤ Λ → (fam L u).hullIn X κ Λ = (fam L u).hull X Λ) : Dim L.S.V.const κ Y p := by
  filter_upwards [eventually_ge_atTop p] with W l
  have a := hull_sub_le x p0 l (full.antisymm' (price_hull_le_parameter₂ x.over p0.le))
  rw [volume_eq_vol (.cls _), v, sub_self, mul_zero, sub_nonpos] at a
  have b := (tendsto_hullIn x.over k (p0.le.trans l)).mul s
  rw [h W (p0.le.trans l), a.antisymm (full.trans (hull_mono x.over p0.le l)), mul_one] at b
  refine b.congr' ?_
  filter_upwards [x.over, o] with i x o
  have := x.pos
  simp only [SubsystemClass.share, e, Sys.hull_eq_div]; field_simp; rfl

theorem le_ballAtStep (l : t ≤ R) : B ≤ rung B R t := ⟨le_rfl, mul_le_of_le_one_right B.pos.le (div_le_one_of_le₀ (by gcongr) (by positivity))⟩

variable (O B) in
noncomputable def area (k τ : ℝ) : ℝ := letI α := τ • (1, 0) + k • K.S.cls (O.prod B.members); Surf.dot α α / 2

theorem exists_dims (h : O.Small B) (z : Centre K L) (top : Tendsto u 𝒩 atTop) (R : ℕ) (p : 0 < τ) :
    ∃ T κ, (fam L u).IsPad T κ (fun _ => τ) ∧ (fam L u).Swallows T κ ∧ (∀ i, (T i).Over L.S.V.const L.S.V.field) ∧
      letI P (i) := full (T i * (Fun.map z.emb).sysMap (O.prod B.members) ^ u i)
      Dim L.S.V.const κ P (area O B 1 τ) ∧ ∀ t ≤ R, Dim L.S.V.const κ
        (fun i => (z.vanishing (O.prod B.members)).hamming (u i) ⌈B.radius * (t / (R + 1)) * u i⌉₊ * P i) (area O B 2 τ - weights O B R t) := by
  let V := up z.toHom (O.power B.members u)
  have v : (fam L u).Line V := by obtain ⟨e, q⟩ := exists_changes z.toHom u; simpa only [q] using (O.line_power top B.members).map e
  have hv : HasTerms ((fam L u).cls V) fun _ => z.cl (K.S.cls (O.prod B.members)) := by simpa only [whole_eq] using! hasTerms_whole (O := O) (B := B) z top
  have small (t : Fin R) := h.mono (le_ballAtStep t.2.le)
  obtain ⟨T, κ, pad, w, o, c⟩ := exists_frame (X := Sum.elim (V ^ · : ℕ → _) fun t : Fin R => V * O.hammingBallSystem z (rung B R t) u)
    (Sum.rec (fun k => (v.pow k).over) fun t => v.over.mul ((small t).rational_hammingBallSystem z top).over) p
  have line := pad.box.line
  have pos {X} (x : (fam L u).Rational X) : 0 < (fam L u).vol ((fam L u).cls (T * X)) := by
    refine (pow_pos p 2).trans_le ?_
    rw [← pad.box.cls_cube.2, ← volume_eq_vol (.cls _), ← volume_eq_vol (.cls _)]
    exact volume_mono (.cls _) (.cls _) (by simpa [cls_mul line.rational x] using (Nef.cls X).nonneg)
  let α (k : ℕ) := τ • (1, 0) + (k : ℝ) • K.S.cls (O.prod B.members)
  have terms (k : ℕ) : HasTerms ((fam L u).cls (T * V ^ k)) fun _ => z.cl (α k) := by
    rw [cls_mul line.rational (v.pow k).rational, cls_pow v.rational, pad.box.cls_cube.1]
    simpa only [α, map_add, map_smul, show z.cl (1, 0) = (1, 0) from Prod.ext rfl (map_zero z.prim)] using (HasTerms.rulings.smul τ).add (hv.smul k)
  have whole (k : ℕ) : Dim L.S.V.const κ (fun i => full ((T * V ^ k) i)) (area O B k τ) := by
    have l := line.mul (v.pow k)
    have e : _ = area O B k τ := ((terms k).vol_eq top).trans (by rw [Surf.IsChange.dot_cl]; rfl)
    have p := e ▸ pos (v.pow k).rational
    exact dim_of_flat (l.over.mono fun _ => over_full.2) (tendsto_const_nhds.congr' (l.over.mono fun i o => by simpa [SubsystemClass.share] using (div_self o.pos.ne').symm))
      (fun _ => sub_full _) pad.unit_pos l.rational e p (by rw [l.hull_eq p.le, e, min_self]) (c (.inl k))
  refine ⟨T, κ, pad, w, o, by simpa [V, up_apply] using whole 1, ?_⟩
  rintro (_ | t) l
  · have e (X : SubsystemClass (Fun L.k)) (m) : X.hamming m 0 = full (X.whole ^ m) := by rw [← whole_hamming X m 0]; simp [SubsystemClass.hamming]
    convert whole 2 using 2
    · simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, Nat.ceil_zero, e, ← full_mul]; simp [V, up_apply, sq]; ac_rfl
    · simp [weights]
  have s := small ⟨t, l⟩
  have r := s.rational_hammingBallSystem z top
  have x := line.mul v
  have e : (fam L u).vol ((fam L u).cls (T * V * O.hammingBallSystem z (rung B R t) u)) = area O B 2 τ - weights O B R (t + 1) := by
    have := ((terms 2).sub (s.hasTerms_drop z top)).vol_eq top
    rw [s.dot_sub_sq] at this
    convert this using 2
    · rw [sq, ← mul_assoc, cls_mul x.rational r, cls_mul x.rational v.rational, Origin.drop]; change _ = _ - ((fam L u).cls V - (fam L u).cls _); abel
    · simp only [area, α, weights, Nat.cast_ofNat]; ring
  have p := pos (v.rational.mul r)
  rw [← mul_assoc, e] at p
  have := dim_of_flat (Y := fun i => O.ham z (rung B R t) (u i) * full ((T * V) i)) (x.over.mono fun _ o => (O.fixed_hamming ..).isOver.mul (over_full.2 o))
    (((s.proper.tendsto_share z).comp top).congr' (x.over.mono fun i o => by beta_reduce; rw [share_mul, SubsystemClass.share.eq_1 (full _), sub_full, whole_full, div_self o.pos.ne', mul_one]; rfl))
    (fun _ => by rw [SubsystemClass.sub_mul, sub_full, mul_comm]; rfl) pad.unit_pos (x.rational.mul r) e p
    (by simpa only [e, min_self] using s.min_le_hull z top x p.le) (mul_assoc T .. ▸ c (.inr ⟨t, l⟩))
  simpa [Origin.ham, V, up_apply] using this

end RankTwoForms.Hybrid.RescaledLength
