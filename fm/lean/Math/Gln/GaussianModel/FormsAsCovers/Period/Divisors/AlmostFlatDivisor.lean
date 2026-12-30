import Gln.GaussianModel.FormsAsCovers.Period.FibreDegree

namespace FormsAsCovers.Period

open FormsAsCovers.Tests Filter Topology Space Sheaves

variable {P : Type} {Y : Space P} {E J S U V : P → ℝ}

variable (Y S V) in
structure IsFlat : Prop where
  div : V ∈ Y.Div
  nonneg : 0 ≤ V
  flat : Y.FlatOn {p | 0 < S p} V

theorem IsFlat.eventually (h : IsFlat Y S V) (s : S ∈ Y.Div) : ∀ᶠ T in Y.rich, FlatAt T S V := eventually_flatAt s h.1 h.2 h.3

theorem box_close (s : S ∈ Y.Div) (pos : 0 ≤ S) (j : IsFlat Y S J) (v : IsFlat Y S V) (e : IsFlat Y S E) (u : U ∈ Y.Div) (nonneg : 0 ≤ U) (le : U ≤ V)
    (onV : Below (J ⊓ V) S) (onE : Below (J ⊓ E) S) {k : ℝ} (hk : 0 ≤ k) (near : ∀ p, 0 < J p → 4 * (V p - U p - k * S p) ≤ E p) :
    ∀ᶠ T in Y.rich, ∀ ⦃ρ a t R⦄, HasSummands T ρ → T.IsTest (T.LiesOn S) a t → 1 ≤ R → T.Dom R U → ∀ M,
      |t (T.cone V (T.cone J M)) - t (T.cone U (T.cone J M))| ≤ a * (ρ * ((T.cost R + T.cost 1) * (T.cost 1 * T.mass (T.cone E (T.cone J M))))) := by
  obtain ⟨X, hX⟩ : ∃ X, X = (V - U) ⊓ k • S := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = V - U - X := ⟨_, rfl⟩
  have xd : X ∈ Y.Div := hX ▸ inf_div (sub_mem v.1 u) (Submodule.smul_mem _ _ s)
  have dd : D ∈ Y.Div := hD ▸ sub_mem (sub_mem v.1 u) xd
  have xp : 0 ≤ X := hX ▸ le_inf (sub_nonneg.2 le) (smul_nonneg hk pos)
  have dp : 0 ≤ D := by rw [hD, hX]; exact sub_nonneg.2 inf_le_left
  have sum : X + D + U = V := by rw [hD]; abel
  have small (p) (q : 0 < J p) : 4 * D p ≤ E p := by
    have : 0 ≤ E p := e.2 p
    simp only [hD, hX, Pi.sub_apply, Pi.inf_apply, Pi.smul_apply, smul_eq_mul]
    rcases min_choice (V p - U p) (k * S p) with o | o <;> linarith [near p q]
  filter_upwards [j.eventually s, v.eventually s, e.eventually s, eventually_div xd, eventually_div dd, eventually_inf j.1 v.1, eventually_inf j.1 e.1,
    eventually_countable_forall.2 fun n : ℕ => eventually_div (inf_div (Submodule.smul_mem _ (2 : ℝ) dd) (Submodule.smul_mem _ (2 : ℝ) (nsmul_mem j.1 n)))]
    with T j v e xd dd infV infE inf ρ a t R summand test one dom M
  have x : T.Eff X := ⟨xd, xp⟩; have d : T.Eff D := ⟨dd, dp⟩; have u : T.Eff U := ⟨dom.div, nonneg⟩
  have g : T.Eff (X + D) := ⟨add_mem xd dd, add_nonneg xp dp⟩
  have on {G} (o : T.Eff G) (l : G ≤ V) (M) : T.LiesOn S (T.cone G (T.cone J M)) :=
    (infV _ ((thick_liesOn _).cone o (liesOn_cone j.1 M)) ((liesOn_cone o _).mono fun p _ => l p)).of_isBelow onV
  have gl : X + D ≤ V := sum ▸ le_add_of_nonneg_right nonneg
  have onX (M) : T.LiesOn S (T.cone X M) := (liesOn_cone x M).of_le k fun p _ => hX ▸ min_le_right ..
  have tri := T.cone_add g u (T.cone J M)
  rw [sum] at tri
  rw [test.1 tri ((thick_liesOn _).twist _ (on g gl M)) (on v.1 le_rfl M) (on u le M), add_sub_cancel_right, ← T.cone_twist g (neg_mem u.1),
    ← T.cone_twist j.1 (neg_mem u.1), T.cone_comm g j.1, T.cone_comm e.1 j.1]
  have long := j.multiples test ((infE _ (liesOn_cone j.1 _) ((thick_liesOn _).cone j.1 (liesOn_cone e.1 M))).of_isBelow onE)
  set μ := T.cost 1 * T.mass (T.cone J (T.cone E M))
  set c := (T.cost 1 + 1) * T.mass (T.twist (-D) (T.cone X (T.twist (-U) M)))
  set c' := (T.cost 1 + 1) * T.mass (T.cone E (T.cone X (T.twist (-D) (T.twist (-U) M))))
  have := T.cost_cut_constant_pos le_rfl; have := T.cost_cut_constant_pos one; have := summand.1; have := test.2
  have key (n : ℕ) : n * |t (T.cone J (T.cone (X + D) (T.twist (-U) M)))| ≤ a * (c + ρ * (T.cost R * (n * μ) + (T.cost 1 * (n * μ) + c'))) := by
    have f := j.nsmul n
    obtain ⟨o, eq, -⟩ := j.multiples test (T.cone_comm g j.1 _ ▸ on g gl (T.twist (-U) M)) n
    have two {G} (o : T.Eff G) : T.Eff ((2 : ℝ) • G) := ⟨Submodule.smul_mem _ _ o.1, smul_nonneg zero_le_two o.2⟩
    have kills (M) : T.Kills E (T.cone (n • J) (T.cone D M)) := T.kills_mono (T.kills_inf (two d) (two f.1) (inf n)
      (T.cone_comm d f.1 M ▸ T.kills_cone d _) (T.kills_cone f.1 _)) fun p q => by
        change 0 < 2 * min (2 * D p) (2 * n • J p) at q
        change 2 * min (2 * D p) (2 * n • J p) ≤ _
        rw [nsmul_eq_mul] at q ⊢
        have : 0 < n * J p := by linarith [min_le_right (2 * D p) (2 * (n * J p))]
        linarith [small p (pos_of_mul_pos_right this n.cast_nonneg), min_le_left (2 * D p) (2 * (n * J p))]
    have first : T.mass (T.cone (n • J) (T.cone E (T.twist (-U) M))) ≤ T.cost R * (n * μ) := by
      grw [T.cone_twist e.1 (neg_mem u.1), T.cone_twist f.1 (neg_mem u.1), dom.neg.mass_le one, (long n).2.2]
    have second : T.mass (T.cone (n • J) (T.cone E (T.twist (-D) (T.twist (-U) M)))) ≤ T.cost 1 * (n * μ) + c' := by
      have back : T.twist (-X) (T.twist (-D) (T.twist (-U) M)) = T.twist (-V) M := by
        rw [← T.twist_add (neg_mem xd) (neg_mem dd), ← neg_add, ← T.twist_add (neg_mem g.1) (neg_mem u.1), ← neg_add, sum]
      refine (T.mass_ext (T.cone_ext f.1 (T.cone_ext e.1 (T.ext_cone x _)))).trans (add_le_add ?_ (f.mass_cone ((thick_liesOn _).cone e.1 (onX _))))
      grw [back, T.cone_twist e.1 (neg_mem v.1.1), T.cone_twist f.1 (neg_mem v.1.1), v.mass_twist (long n).1, (long n).2.2]
    nth_rw 1 [← Nat.abs_cast n]
    rw [← abs_mul, ← eq]
    refine (test.le o).trans (mul_le_mul_of_nonneg_left ((T.mass_ext (T.cone_ext f.1 (T.cone_add x d _))).trans (add_le_add
      (f.mass_cone ((thick_liesOn _).twist _ (onX _))) ((summand.le e.1 (kills _)).trans (mul_le_mul_of_nonneg_left ?_ summand.1)))) test.2)
    rw [T.cone_comm e.1 f.1]
    linarith [mass_third (T.cone_ext f.1 (T.cone_ext e.1 (T.ext_cone d (T.twist (-U) M))))]
  by_contra! lt
  obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 lt) (a * (c + ρ * c'))
  rw [nsmul_eq_mul] at l
  linarith [key n]

theorem box_congr (s : S ∈ Y.Div) (pos : 0 ≤ S) (j : IsFlat Y S J) (v : IsFlat Y S V) (u : U ∈ Y.Div) (nonneg : 0 ≤ U) (le : U ≤ V)
    (onV : Below (J ⊓ V) S) (eq : ∀ p, 0 < J p → V p = U p) :
    ∀ᶠ T in Y.rich, ∀ ⦃ρ a t⦄, HasSummands T ρ → T.IsTest (T.LiesOn S) a t → ∀ M, t (T.cone V (T.cone J M)) = t (T.cone U (T.cone J M)) := by
  filter_upwards [box_close (E := 0) s pos j v ⟨zero_mem _, le_rfl, ⟨0, zero_mem _, fun _ _ => rfl⟩, 0, zero_mem _, fun _ _ => neg_zero⟩ u nonneg le onV
    ⟨0, le_rfl, by rw [inf_eq_right.2 j.2]; simp⟩ le_rfl fun p q => by simp [eq p q], eventually_div u] with T h u ρ a t sum test M
  obtain ⟨R, one, dom⟩ := T.exists_dom u
  simpa [(liesOn_cone ⟨zero_mem _, le_rfl⟩ (T.cone J M)).mass_eq le_rfl, sub_eq_zero] using h sum test one dom M

theorem eventually_swap {p : ℕ → Sheaves P → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ T in Y.rich, p n T) : ∀ᶠ T in Y.rich, ∀ᶠ n in atTop, p n T :=
  (eventually_countable_forall.2 fun n => eventually_imp_distrib_left.2 (@id (∀ᶠ T in Y.rich, p n T))).mono fun _ k => h.mono k

end FormsAsCovers.Period
