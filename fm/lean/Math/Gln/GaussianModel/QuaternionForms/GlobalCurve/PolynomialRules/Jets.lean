import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Kernels
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Entire
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Ideals

noncomputable section
namespace QuaternionForms.Global.Polys
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {β P : Profile Z} {ε : ℝ} {j : ℕ → Entire L}
  {v : Poly (Entire L)} {w : ℕ}

@[simp] theorem ofEnt_mem_width : ofEnt v ∈ width L w ↔ v ∈ width _ w := by simp [mem_width, ← CSubring.Ty.coe_inj]
theorem ofEnt_add (u v : Poly (Entire L)) : ofEnt (u + v) = ofEnt u + ofEnt v := by ext; simp
theorem ofEnt_mul (a : Entire L) : ofEnt (op a • v) = op (a : L) • ofEnt v := by ext; simp
theorem ofEnt_copy (g : 𝔖) : ofEnt (g • v) = g • ofEnt v := by ext; simp
theorem ofEnt_single (n) : ofEnt (.single n 1) = .single n (1 : L) := Finsupp.mapRange_single

theorem map_eq_sum (f : Poly L →ₗ[Lᵐᵒᵖ] L) {v} (m : v ∈ width L w) : f v = ∑ n ∈ .range w, f (.single n 1) * v n := by
  nth_rw 1 [← sum_single m]; simp only [map_sum, map_smul]; rfl

def Exact (T : Kernels α) (β : Profile Z) (j : ℕ → Entire L) : Prop := ∀ w, Kills (T.K β) w (j ·)

theorem kills_copy {X Y} {g : 𝔖} (h : Kills X w (j · : ℕ → L)) (l : ∀ v ∈ Y, g⁻¹ • v ∈ X) : Kills Y w ((g • j) · : ℕ → L) := fun v m k => by
  simpa [Finset.smul_sum] using congrArg (g • ·) (h _ (l v m) (by simpa [mem_width, smul_eq_zero_iff_eq] using k))

variable {T : Kernels α} (R : Rules α κ)

theorem Exact.mul (h : Exact T β j) (a : Entire L) : Exact T β (a * j ·) := fun w v m k => by
  simpa [Finset.mul_sum, mul_assoc] using congrArg ((a : L) * ·) (h w v m k)

theorem Exact.copy (h : Exact T β j) {g : 𝔖} (e : g • T.frame = T.frame) : Exact T β (g • j) :=
  fun w => kills_copy (h w) fun _ => T.smul_mem (inv_smul_eq_iff.2 e.symm)

theorem eventually_entire (P) (p : 0 < ε) : ∀ᶠ w in atTop, ∀ f : Poly L →ₗ[Lᵐᵒᵖ] L, R.K P ≤ f.ker → ∀ a : L,
    (∀ v ∈ width _ w, a * f (ofEnt v) ∈ entire L) → ∃ b, ‖a - b‖ ≤ ε ∧ ∀ v, b * f (ofEnt v) ∈ entire L := by
  choose w h using fun n : ℕ => R.wide P (ε := ε / 2 / 2 ^ n) (by positivity)
  filter_upwards [eventually_ge_atTop (w 0)] with u l f k a o
  let G n (b : L) := ∀ v ∈ width _ (w n + n), b * f (ofEnt v) ∈ entire L
  have step n b (g : G n b) : ∃ c, G (n + 1) c ∧ dist b c ≤ ε / 2 / 2 ^ n := by
    obtain ⟨t, q, s, l⟩ := h n (w (n + 1) + (n + 1))
    obtain ⟨r, -, z, ⟨x, d⟩, -⟩ := exists_projection (b * (f (ofEnt t) * q))
    refine ⟨(1 - r) * b, fun v m => ?_, ?_⟩
    · simp only [SetLike.le_def, Submodule.mem_sup, Submodule.mem_span_singleton, MulOpposite.exists] at l
      obtain ⟨_, ⟨v, m', y, n, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := l m
      convert MulMemClass.mul_mem (1 - r).mem (g v (width_mono le_self_add m')) using 1
      have := congrArg (· * (c : L)) z
      simp only [mul_assoc] at this
      simp [ofEnt_add, ofEnt_mul, show f (ofEnt y) = 0 from k n, mul_add, sub_mul, mul_assoc, this]
    · simpa [dist_eq_norm, sub_mul, d, mul_assoc] using (rank_mul_le_mid (b * f (ofEnt t)) q (x * b)).trans s
  choose! F g d using step
  let s : ℕ → L := Nat.rec a F
  have m n : G n (s n) := Nat.rec (fun v m => o v (width_mono l m)) (fun n => g n _) n
  have c n : dist (s n) (s (n + 1)) ≤ ε / 2 / 2 ^ n := d n _ (m n)
  obtain ⟨b, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two c)
  refine ⟨b, by simpa [dist_eq_norm, s] using dist_le_of_le_geometric_two_of_tendsto₀ c t, fun v => isClosed_entire.mem_of_tendsto (t.mul_const _) ?_⟩
  exact (eventually_width v).mono fun n k => m n v (width_mono le_add_self k)

theorem exists_ker (T : Kernels α) (l : β.mass ≤ 1) : ∃ f : Poly L →ₗ[Lᵐᵒᵖ] L, f.ker = T.K β := by
  have top : width L 1 ⊔ T.K β = ⊤ := top_unique <| (T.saturated β).sup_of_field (fg_width 1) <| by
    have := Rk.sup_left (width L 1) ⊤ (T.K β)
    rw [sup_top_eq, T.rk_top, T.corank, min_eq_right (by simpa)] at this
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (this.symm.trans (add_zero _).symm)
  have : Module.Finite Lᵐᵒᵖ (Poly L ⧸ T.K β) := ⟨(Submodule.map_mkQ_eq_top ..).2 ((sup_comm ..).trans top) ▸ (fg_width 1).map _⟩
  have := (T.saturated β).isLat
  obtain ⟨i, p, e⟩ := IsLat.exists_split (A := L) (M := Poly L ⧸ T.K β) (N := L) (by simpa [T.rk_top])
  exact ⟨i ∘ₗ (T.K β).mkQ, by rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (LeftInverse.injective e)), Submodule.ker_mkQ]⟩

theorem exists_exact {e : Const L} (i : e * e = e) (r : ‖e‖ ≤ β.mass) (l : β.mass ≤ 1) (p : 0 < ε) : ∃ (j : _) (w : ℕ) (φ : ℕ → Const L),
    Exact R.T β j ∧ (∀ n, (e * j n : L) = j n) ∧ ‖(e - ∑ n ∈ .range w, (j n * φ n : L))‖ ≤ ε := by
  obtain ⟨f, k⟩ := exists_ker R.T l
  obtain ⟨w, h, o⟩ := ((eventually_entire R β p).and (eventually_ge_atTop 1)).exists
  obtain ⟨c, row⟩ := exists_entire_row fun n : Fin w => f (.single n 1)
  choose x m s using row
  generalize hd : ∑ n : Fin w, f (.single n 1) * c n = d at s
  have sum {v} (u : v ∈ width L w) : f v = d * ∑ n, x n * v n := by simp [map_eq_sum f u, Finset.sum_range, s, Finset.mul_sum, mul_assoc]
  have big := Rk.mono_left (Y := ⊥) (X := (width L w).map f) (X' := img d) (Submodule.map_le_iff_le_comap.2 fun v u => by simp [sum u])
  rw [Rk.map_bot, k, R.corank, Rk_img, rkOf_field, min_eq_right (l.trans (by simpa)), ENNReal.ofReal_le_ofReal_iff (by simp)] at big
  obtain ⟨y, q⟩ := OpField.regular d
  obtain ⟨t, e', z, -, u, -, n⟩ := exists_projection (1 - y * d)
  rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc d, q]), rank_quasi_mul q] at n
  obtain ⟨a, b, ab⟩ := exists_factor (x := e) (y := 1 - e') (by have := norm_sub_norm_le 1 e'; simp at this; linarith)
  have yd : (a * (1 - t) * y * d : L) = a * (1 - t) := by
    rw [mul_assoc, mul_assoc]; congr 1; rw [← sub_eq_zero, ← sub_eq_zero.2 z]; noncomm_ring
  obtain ⟨g, near, ent⟩ := h f k.ge (a * (1 - t) * y) fun v u => by
    rw [sum (ofEnt_mem_width.2 u), ← mul_assoc, yd]
    exact MulMemClass.mul_mem ((entire L).ofConst a * (1 - t)).mem (sum_mem fun n _ => MulMemClass.mul_mem (m n) (v n).mem)
  replace i : (e * e : L) = e := congrArg Const.val i
  refine ⟨fun n => (entire L).ofConst e * .mk _ (ent (.single n 1)), w, fun n => if h : n < w then c ⟨n, h⟩ * ((1 - e') * b) else 0,
    Exact.mul (fun w v m u => ?_) _, by simp [← mul_assoc, i], le_trans (le_of_eq (congrArg _ ?_)) ((rank_mul_le_mid (e : L) _ (d * ((1 - e') * b))).trans near)⟩
  · simp [ofEnt_single, mul_assoc, ← Finset.mul_sum, ← map_eq_sum f u, show f v = 0 from k.ge m]
  have : (a * (1 - t) * y * (d * ((1 - e') * b)) : L) = e := by
    rw [← mul_assoc, yd, ← ab, ← mul_assoc, mul_assoc (a : L), one_sub_mul, mul_one_sub (t : L), u]; simp
  rw [mul_assoc (e : L), sub_mul _ g, this, mul_sub (e : L), i, ← hd]
  simp [Finset.sum_range, ofEnt_single, Finset.sum_mul, Finset.mul_sum, mul_assoc]

theorem eventually_unit : ∀ᶠ β in Profile.thin (1 : Z), ∃ (n : ℕ) (j : Fin n → ℕ → Entire L),
    ((∀ i, Exact R.T β (j i)) ∧ ∃ (m : Fin n → ℕ) (a : Fin n → Entire L), ∑ i, j i (m i) * a i = 1) ∧ j ⫫ R.swap • R.frame := by
  filter_upwards [(Profile.tendsto_mass_thin 1).eventually (Ioo_mem_nhdsGT one_pos)] with β ⟨p, l⟩
  let I : RIdeal (Entire L) := .span _ {a | ∃ j n, Exact R.T β j ∧ j n = a}
  obtain ⟨e, i, r⟩ := exists_idempotent (Const L) p.le l.le
  obtain ⟨j, w, φ, h, -, near⟩ := exists_exact R i r.le l.le (half_pos p)
  let s := ∑ n ∈ .range w, j n * (entire L).ofConst (φ n)
  obtain ⟨a, m, u⟩ := exists_rank_one (entire L).serves (I := I) (fun r _ m => (show I ≤ I.colon r from Submodule.span_le.2 <| by
      rintro _ ⟨j, n, h, rfl⟩; exact Submodule.subset_span (R := (Entire L)ᵐᵒᵖ) ⟨_, n, h.mul r, rfl⟩) m) isCompact_univ
    fun x _ => ⟨s, sum_mem fun n _ => I.mul_mem (Submodule.subset_span ⟨j, n, h, rfl⟩) _, by
      have := x.abs_rank_sub_le ((entire L).ofConst e) s
      rw [show (s : L) = _ from map_sum (entire L).incl .., show x.rank _ = ‖e‖ by obtain ⟨E, _, x, rfl⟩ := x.exists_eq_type; exact (x.comp (entire L).ofConst).rank_map e] at this
      linarith [le_of_abs_le (this.trans near)]⟩
  obtain ⟨n, c, g, e⟩ := Submodule.mem_span_set'.1 (I.mem_of_dvd m ((Entire.isUnit_iff.2 fun x => u x trivial).dvd (a := 1)))
  choose j m h k using fun i => (g i).2
  refine ⟨n, R.apart.exists_fresh ⟨j, h, m, fun i => (c i).unop, by simp only [k]; exact e⟩ fun g f j ⟨h, m, a, e⟩ => ⟨fun i => (h i).copy f, m, g • a, ?_⟩⟩
  simpa [Finset.smul_sum] using congrArg (g • ·) e

theorem exists_basis (T : Kernels α) (P) : ∃ b : ℕ → Poly (Entire L), .span _ (range b) = entPart (T.K P) ∧ (fun n => ⇑(b n)) ⫫ T.swap • T.frame := by
  let : HasRank (Entire L) := ⟨fun a => ‖(a : L)‖⟩
  have : Bezout (Entire L) := ⟨_, _, _, _, (entire L).ofConst, (entire L).incl, fun _ _ => CSubring.Ty.ext, fun _ => rfl, fun x => by
    obtain ⟨p, e, l, d, r, s, -⟩ := exists_projection x
    exact ⟨e, p, (entire L).ofConst e, Const.ext (by rw [Const.coe_mul]; nth_rw 1 [← s, mul_assoc, r, s]), CSubring.Ty.ext s, CSubring.Ty.ext r,
      img_eq_img.2 ⟨d, x, l.symm⟩⟩⟩
  have s : Saturated (entPart (T.K P)) := fun X z v m => T.saturated P (X := Lᵐᵒᵖ ∙ ofEnt v) (by
    refine nonpos_iff_eq_zero.1 (le_trans ?_ ((Rk.mono_left (X := _ ∙ v) (by simpa)).trans z.le))
    simp only [Rk_span]
    exact le_iInf₂ fun a m => iInf₂_le (a : L) (by rwa [← ofEnt_mul])) (Submodule.mem_span_singleton_self _)
  choose t e using fun w => s.fg_inf (fg_width w)
  obtain ⟨b, r⟩ := ((countable_iUnion fun w => (t w).countable_toSet).insert 0).exists_eq_range (by simp)
  have span : .span _ (range b) = entPart (T.K P) := by
    simp only [← r, Submodule.span_insert_zero, Submodule.span_iUnion, e]
    exact le_antisymm (by simp) fun v m => (eventually_width v).exists.elim fun w k => Submodule.mem_iSup_of_mem w (Submodule.mem_inf.2 ⟨k, m⟩)
  obtain ⟨g, f, p⟩ := T.apart.exists_copy fun n => ⇑(b n)
  have copy {g : 𝔖} {v} (f : g • T.frame = T.frame) (m : v ∈ entPart (T.K P)) : g • v ∈ entPart (T.K P) := by simpa [ofEnt_copy] using T.smul_mem f m
  refine ⟨g • b, le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun n => copy f (span.le (Submodule.subset_span ⟨n, rfl⟩)))) fun v m => ?_, p⟩
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (span.ge (copy (inv_smul_eq_iff.2 f.symm) m))
  rw [← smul_inv_smul g v, ← e, Finsupp.smul_sum]
  refine sum_mem fun n _ => ?_
  convert Submodule.smul_mem _ (op (g • (c n).unop)) (Submodule.subset_span (mem_range_self (f := g • b) n)) using 1
  ext; simp [MulOpposite.smul_eq_mul_unop]

end QuaternionForms.Global.Polys
