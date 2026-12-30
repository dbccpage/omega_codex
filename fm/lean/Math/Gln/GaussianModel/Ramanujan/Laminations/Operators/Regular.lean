import Gln.GaussianModel.Ramanujan.Laminations.Operators.LinearEquations
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Koszul.RightResolution
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalSplitting
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Parameters
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.Main

namespace RamanujanBound.LeafTransversalData.Words

open Filter Variety Finset

variable {k : Type} [Field k] {X : Variety k} {U : Type} [AddCommGroup U] [Module k U] {δ g h : X.G} {p : ℕ} [hp : Fact p.Prime]
  {σ : Type} [Fintype σ] [LinearOrder σ]

private theorem tendsto {m : ℕ} (h : 0 < m) : Tendsto (fun e => p ^ e * m) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ h) (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)

omit [Fintype σ] [LinearOrder σ] in
private theorem noZero_pow {s : σ → X.Form} (h : X.NoZero s) (n : ℕ) : X.NoZero fun j => s j ^ n :=
  h.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ⟨n, Ideal.subset_span ⟨j, rfl⟩⟩)))

variable [X.Integral] [CharP k p] (W : Words U δ p)

theorem exists_d_eq {s : σ → X.Form} {i : ℕ} (n : ℕ)
    (H : ∀ a, ∃ t : X.Form, t.val ∉ X.torsion X.A ∧ ∀ᶠ e in atTop, ∀ c, X.O.Cochain (fun j => s j ^ p ^ e) i (p ^ e • g + a) c →
      Koszul.d (fun j => (s j ^ p ^ e).val) c = 0 → ∃ b, n • Koszul.d (fun j => (s j ^ p ^ e).val) b = t.val • c)
    {c} (hc : W.mod.Cochain s i g c) (z : Koszul.d (fun j => (s j).val) c = 0) : ∃ b, n • Koszul.d (fun j => (s j).val) b = c := by
  let q (T : Finset σ) := g + ∑ j ∈ T, (s j).deg
  have mem T V : Koszul.coef (fun j => (s j).val) V T ∈ X.deg (q V - q T) := sum_mem fun j m => by
    split_ifs with e
    · exact zsmul_mem (by simpa [q, ← e, sum_erase_eq_sub m] using (s j).mem) _
    · exact zero_mem _
  have pow e T V : frob X.A p e (Koszul.coef (fun j => (s j).val) V T) = Koszul.coef (fun j => (s j ^ p ^ e).val) V T := by
    simp only [Koszul.coef, map_sum, apply_ite, map_zsmul, map_zero]; rfl
  refine (solves (W := W) (z := c) (d := q) (q := q) (r := Sum.elim q q) (f := fun T V => n • Koszul.coef (fun j => (s j).val) V T)
    (g := fun T => Sum.elim (Koszul.coef (fun j => (s j).val) · T) fun V => if T = V then if #V = i then 0 else 1 else 0)
    (fun _ _ => nsmul_mem (mem ..) _) ?_ (fun a => ?_) hc.mem ?_).imp fun b e => funext fun V => ?_
  · rintro T (V | V)
    · exact mem ..
    · dsimp only [Sum.elim_inr]; split_ifs <;> simp [X.one_mem, *]
  · refine (H a).imp fun t h => ⟨h.1, h.2.mono fun e H m hm E => ?_⟩
    simp only [← frob_apply X.A p e, map_nsmul, pow, Sum.forall, Sum.elim_inl, Sum.elim_inr, apply_ite (frob X.A p e), map_zero, map_one] at E ⊢
    refine (H m ⟨fun T => ?_, fun T ne => by simpa [ne] using E.2 T⟩ (funext fun V => (Koszul.d_eq_sum ..).trans (E.1 V))).imp fun b e V => ?_
    · simpa only [q, Form.deg_pow, smul_add, smul_sum, add_right_comm] using hm T
    · simpa [Koszul.d_eq_sum, mul_sum, mul_assoc] using congrFun e V
  · rintro (V | V)
    · exact (Koszul.d_eq_sum ..).symm.trans (congrFun z V)
    · simpa using hc.zero V
  · simp only [← e, Pi.smul_apply, Koszul.d_eq_sum, smul_sum, smul_assoc]

variable [X.Projective] (S : X.System σ) (hS : X.Polarises S.deg)

include hS in
theorem regular : W.mod.Regular S.deg S.deg := (Mod.regular_iff S hS).2 fun n i c hc z => by
  refine (W.exists_d_eq 1 (fun a => ⟨1, one_ne, ?_⟩) hc z).imp fun _ => (one_smul ..).symm.trans
  filter_upwards [eventually_all.2 fun T : Finset σ => (tendsto (p := p) (n + #T).succ_pos).eventually (hS.eventually_good X.O a)] with e H
  simp only [Form.val_one, one_smul]
  refine Mod.koszulExact_of_good (M := X.O) (noZero_pow (s := S.form) S.irr_le _) fun T _ => ?_
  convert H T using 1
  simp only [Form.deg_pow, System.form_deg, sum_const, Nat.succ_eq_add_one]; module

include hS in
theorem deep {x : X.Point} {D : ℕ} (hx : X.O.DeepAt D x) : W.mod.Deep D S.deg (-S.deg) := fun i l n => by
  let s (j) := S.form j ^ (n + 2)
  have hs : X.NoZero s := noZero_pow (s := S.form) S.irr_le _
  have hs' e : X.NoZero fun j => s j ^ p ^ e := noZero_pow hs _
  have deg (T : Finset σ) (h : T.Nonempty) : ∃ m : ℕ, -S.deg - n • S.deg + ∑ j ∈ T, (s j).deg = S.deg + m • S.deg := by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 h.card_pos
    exact ⟨m * (n + 2), by simp only [s, Form.deg_pow, System.form_deg, sum_const, e]; module⟩
  have good (T : Finset σ) (h : T.Nonempty) : W.mod.Good (-S.deg - n • S.deg + ∑ j ∈ T, (s j).deg) :=
    let ⟨m, e⟩ := deg T h; e ▸ W.regular S hS m
  have ev (a) : ∀ᶠ e in atTop, ∀ T : Finset σ, T.Nonempty → X.O.Good (p ^ e • (-S.deg - n • S.deg) + a + ∑ j ∈ T, (s j ^ p ^ e).deg) :=
    eventually_all.2 fun T => eventually_imp_distrib_left.2 fun h => (deg T h).elim fun m d =>
      ((tendsto (p := p) m.succ_pos).eventually (hS.eventually_good X.O a)).mono fun e H => by
        convert H using 1
        simp only [Form.deg_pow (s _), ← smul_sum, eq_sub_of_add_eq' d, Nat.succ_eq_add_one]; module
  have kill (a) : ∃ t : X.Form, t.val ∉ X.torsion X.A ∧ ∀ᶠ e in atTop, ∀ c ∈ (X.O.H i).deg (p ^ e • (-S.deg - n • S.deg) + a), t.val • c = 0 :=
    (hx _ hS.ample a i l).imp fun t h => ⟨fun m => h.1 (generic_le x (X.generic_ideal ▸ m)), ((tendsto (p := p) n.succ_pos).eventually h.2).mono fun e H => by
      rwa [show p ^ e • (-S.deg - n • S.deg) + a = a - (p ^ e * (n + 1)) • S.deg by module]⟩
  obtain _ | i := i
  · refine (Mod.H_zero_eq_bot_iff hs good).2 fun c hc z => (W.exists_d_eq 0 (fun a => (kill a).imp fun t h => ⟨h.1, ?_⟩) hc z).elim fun _ e => by rw [← e, zero_smul]
    filter_upwards [h.2, ev (a + t.deg)] with e h G c hc z
    obtain ⟨c, m, rfl⟩ := hc.exists_pad
    obtain ⟨u, -, H⟩ := X.O.exists_class_zero (hs' e)
    let c' : Mod.ker (X.O.koszulD (fun j => s j ^ p ^ e) 1) := ⟨c, Mod.koszulD_eq_zero.2 z⟩
    have : t.val • c = 0 := congrArg Subtype.val ((H _ G).2 (t.val • c') (Mod.smul_mem' _ t.mem m) ((map_smul ..).trans (h _ (u.map_mem (m := c') m))))
    exact ⟨0, by rw [← map_smul (X.O.pad _ _), this]; simp⟩
  · refine (Mod.H_succ_eq_bot_iff hs good).2 fun c hc z => (W.exists_d_eq 1 (fun a => (kill a).imp fun t h => ⟨h.1, ?_⟩) hc z).imp fun _ => (one_smul ..).symm.trans
    filter_upwards [h.2, ev (a + t.deg)] with e h G c hc z
    obtain ⟨c, m, rfl⟩ := hc.exists_pad
    obtain ⟨u, H⟩ := X.O.exists_class_succ (hs' e) i
    let c' : Mod.ker (X.O.koszulD (fun j => s j ^ p ^ e) (i + 2)) := ⟨c, Mod.koszulD_eq_zero.2 z⟩
    obtain ⟨b, hb⟩ := ((H _ G).2 (t.val • c') (Mod.smul_mem' _ t.mem m)).1 ((map_smul ..).trans (h _ (u.map_mem (m := c') m)))
    exact ⟨X.O.pad _ _ b, (one_smul ..).trans ((Mod.pad_koszulD b).symm.trans (by rw [hb]; exact map_smul (X.O.pad _ _) t.val c))⟩

theorem exists_regular : ∃ h, X.Polarises h ∧ W.mod.Regular h h := let ⟨S, h, _⟩ := X.exists_noether; ⟨_, h, W.regular S h⟩

theorem resolvable : W.mod.Resolvable := fun n => by
  obtain ⟨h, hh, r⟩ := W.exists_regular
  obtain ⟨l, e, H⟩ := Mod.exists_resolved hh h n
  exact ⟨_, by rwa [List.length_map], H _ r⟩

theorem exists_deep {I : Ideal X.A} (sm : X.SmoothAlong I) (ne : (X.zeros I).Nonempty) :
    ∃ h, X.Polarises h ∧ W.mod.Regular h h ∧ W.mod.Deep X.dim h (-h) := by
  obtain ⟨S, h, -⟩ := X.exists_noether
  obtain ⟨x, z⟩ := ne
  obtain ⟨y, l, m⟩ := x.exists_isMax
  have := sm.regular y (le_trans (α := Ideal X.A) z l)
  exact ⟨_, h, W.regular S h, W.deep S h (x := y) (deepAt_O (by
    simp [IsLocalization.AtPrime.ringKrullDim_eq_height y.ideal y.Ring, y.height_eq, Point.dim, Order.coheight_eq_zero.2 m]))⟩

theorem flatOn {I : Ideal X.A} (sm : X.SmoothAlong I) : X.FlatOn (X.zeros I) W.B := fun x z =>
  let ⟨_, h, r, d⟩ := W.exists_deep sm ⟨x, z⟩
  d.flatOn h (X.isClosed_zeros I) sm.regular r x z

theorem regularSeq {I : Ideal X.A} (sm : X.SmoothAlong I) (ne : (X.zeros I).Nonempty) {s : List X.Form} (r : X.RegularSeq X.A (s.map Form.val)) :
    X.RegularSeq W.B (s.map Form.val) := let ⟨_, h, _, d⟩ := W.exists_deep sm ne; d.regularSeq h.ample r

end RamanujanBound.LeafTransversalData.Words
