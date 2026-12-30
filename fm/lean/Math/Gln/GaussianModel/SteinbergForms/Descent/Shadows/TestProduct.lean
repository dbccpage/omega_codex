import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestTransfer

noncomputable section
namespace SteinbergForms.Descent.Shadow.Nice
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real Kernel Weight

variable {Ω : Lin} [Tensor Ω] {I : Type} [DecidableEq I] [Fintype I] {J : Finset I} {w w' : Weight I} {C : CoinSiteAssignment Ω I} {θ : ℝ}

theorem stable_real (s : w.IsStable) : w.real.IsStable := by
  refine .limit (v := fun n => w.stretch ((1 / (n + 1) : ℝ) * Complex.I)) (fun n => s.stretch (by rw [Complex.mul_I_im, Complex.ofReal_re]; positivity)) fun S => ?_
  simp only [stretch, real]
  generalize (w S).2 = x
  have t : Tendsto (fun n : ℕ => (cos x + (1 / (n + 1) : ℝ) * .I * sin x) * Complex.exp (-x * .I)) atTop (𝓝 (cos x * .exp (-x * .I))) := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat.ofReal.mul_const .I).mul_const (sin x : ℂ)).const_add (cos x : ℂ)).mul_const (Complex.exp (-x * .I))
  refine ⟨.const_mul _ (by convert t.norm using 2; simp [Complex.norm_exp, -Complex.ofReal_cos]), fun n => ?_⟩
  have b := abs_sub_round (x / π)
  generalize round (x / π) = k at b
  obtain ⟨y, rfl⟩ : ∃ y, x = k * π - y := ⟨k * π - x, by ring⟩
  rw [show (k * π - y) / π - k = -y / π by field, abs_div, abs_neg, abs_of_pos pi_pos, div_le_iff₀ pi_pos, _root_.abs_le] at b
  have c : 0 < cos y := (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩).lt_of_ne' (by simpa [cos_int_mul_pi_sub] using right_ne_zero_of_mul n)
  have e : cos (k * π - y) * Complex.exp (-(k * π - y : ℝ) * .I) = cos y * .exp (y * .I) := by
    rw [cos_int_mul_pi_sub]; simp [sub_mul, Complex.exp_sub, mul_assoc, Complex.exp_int_mul]; field
  rw [e] at t
  convert ((Complex.continuousAt_arg (.inl (by simpa [Complex.exp_ofReal_mul_I_re, -Complex.ofReal_cos] using c.ne'))).tendsto.comp t).const_add (k * π - y) using 2
  all_goals first | rfl | rw [Complex.arg_real_mul _ c, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [pi_pos], by linarith⟩]; ring

theorem near_mul {K K' : Kernel Ω I I} {T T' : Table I} {L v R ε M} (o : T.Only L) (o' : T'.Only Lᶜ) (i : Indep K.sub K'.sub) (h : K.Near T v R ε)
    (h' : K'.Near T' v R ε) {j} (r : ‖pos v j‖ ≤ R) (b : |T.p (pos v j)| + |T'.p (pos v j)| + ε ≤ M) :
    ∑ᶠ n, |(K.mul K').h n j - (Table.mul o o').h n (pos v j)| ≤ M * ε := finsum_le fun F => by
  have x := sum_le h r; have y := sum_le h' r
  have e : 0 ≤ ε := x ∅
  generalize pos v j = u at x y b
  obtain ⟨s, m⟩ := ((Cx.finite_h ((K'.spaces Unit).twist j) ()).insert (T'.deg u)).exists_finset
  have k (n) : (K.mul K').h n j - (Table.mul o o').h n u = ∑ a ∈ s, ((K.h (n - a) j - T.h (n - a) u) * K'.h a j + T.h (n - a) u * (K'.h a j - T'.h a u)) := by
    simp only [sub_mul, mul_sub, sub_add_sub_cancel, sum_sub_distrib]; congr 1
    · exact (hasSum_h_mul i n j).unique (hasSum_sum_of_ne_finset_zero fun a z => mul_eq_zero_of_right _ (by_contra fun e => z ((m a).2 (.inr e))))
    · simp [Table.h, m, Table.mul, eq_sub_iff_add_eq]
  have t (T : Table I) (F : Finset ℤ) : ∑ n ∈ F, |T.h n u| ≤ |T.p u| := by simp [Table.h, apply_ite abs]; split <;> simp
  calc _ ≤ ∑ a ∈ s, (ε * (|K'.h a j - T'.h a u| + |T'.h a u|) + |T.p u| * |K'.h a j - T'.h a u|) := by
        simp only [k]; grw [abs_sum_le_sum_abs, sum_comm]; gcongr with a
        grw [abs_add_le]; simp only [sum_add_distrib, abs_mul, ← sum_mul]; gcongr
        · simpa using x (F.map (Equiv.subRight a).toEmbedding)
        · grw [← abs_add_le]; simp
        · simpa using t T (F.map (Equiv.subRight a).toEmbedding)
    _ ≤ _ := by simp only [sum_add_distrib, ← mul_sum]; grw [y, t, ← b]; linarith

abbrev pair (D D' : Datum Ω I I) (J : Finset I) : Datum Ω I I :=
  ⟨D'.K.mul D.K, J.piecewise D.s D'.s, D.v, J.piecewise D.Q D'.Q, D.Z ∪ D'.Z, max D.ε D'.ε⟩

variable {D D' : Datum Ω I I}

theorem h_pair (s : D.Sound C id J) (s' : D'.Sound C id Jᶜ) (o : D.K.Only J) (o' : D'.K.Only ↑Jᶜ) (n G) :
    (pair D D' J).h univ 0 ∅ n G = D.h J 0 ∅ n (((D'.test Jᶜ).twist 0).act G) := by
  have w {D : Datum Ω I I} {J} (s : D.Sound C id J) (k) (m : k ∈ J.toList) (i) (n : i ∉ J) : (D.s k).width i = 0 := by
    obtain ⟨_, e⟩ := s.form k (mem_toList.1 m)
    rw [e]; exact Pi.single_eq_of_ne' (ne_of_mem_of_not_mem (mem_toList.1 m) n) _
  have a := (((D'.K.mul D.K).test_perm (J.piecewise D.s D'.s) (l := univ.toList) (l' := Jᶜ.toList ++ J.toList) (List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _)
    (by simp [List.nodup_append, nodup_toList]) (by ext; simp [em']))).some.trans (test_mul _ o' o
      (fun k m i n => by rw [piecewise_eq_of_notMem _ _ _ (by simpa using m)]; exact w s' k m i (by simpa using n))
      fun k m i n => by rw [piecewise_eq_of_mem _ _ _ (by simpa using m)]; exact w s k m i (by simpa using n)).some)
  rw [D'.K.test_congr (τ := D'.s) (by simp +contextual), D.K.test_congr (τ := D.s) (by simp +contextual)] at a
  exact congrFun₂ (((a.act G).h_eq 0).trans (actMul (by simp [s.coins, s'.coins, disjoint_compl_left]) 0 G).isQuasi.h_eq) n ∅

theorem sound_pair (s : D.Sound C id J) (s' : D'.Sound C id Jᶜ) (v : D.v = D'.v) (d : Disjoint D.Z D'.Z) (c : Disjoint (D.Z ∪ D'.Z) C.all) :
    (pair D D' J).Sound C id univ := by
  have e {p : I → Form Ω I → Set Site → Prop} (a : ∀ k ∈ J, p k (D.s k) (D.Q k)) (b : ∀ k ∈ Jᶜ, p k (D'.s k) (D'.Q k)) (k) (_ : k ∈ univ) :
      p k ((pair D D' J).s k) ((pair D D' J).Q k) := by by_cases m : k ∈ J <;> simp [m, a, b]
  refine ⟨by simp [s.coins, s'.coins], s.countable.union s'.countable, (On _).tens (On.inr s'.on_kernel) (On.inl s.on_kernel),
    e (p := fun k s _ => ∃ g, s = .line k (D.v k) g) s.form (v ▸ s'.form), e (p := fun k s _ => rk s.sub = C.μ k) s.rk_eq s'.rk_eq,
    e (p := fun k s Q => Generic (C.sites k) (C.spare k) Q (C.swap k) s.sub _) (s.generic · · |>.mono (le_max_left ..)) (s'.generic · · |>.mono (le_max_right ..)),
    fun k _ => c.mono_right (C.subset_all k), e (p := fun _ _ Q => Q ⊆ _) (s.subset · · |>.trans Set.subset_union_left) (s'.subset · · |>.trans Set.subset_union_right),
    e (p := fun _ _ Q => On Qᶜ (D'.K.sub.tens D.K.sub)) (fun k m => (On _).tens (On.compl s'.on_kernel (d.mono_left (s.subset k m))) (s.off k m))
      fun k m => (On _).tens (s'.off k m) (On.compl s.on_kernel (d.symm.mono_left (s'.subset k m))), fun k _ l _ n => ?_⟩
  by_cases a : k ∈ J <;> by_cases b : l ∈ J <;> simp only [Function.onFun, Finset.piecewise, a, b, ite_true, ite_false] <;> try rw [← mem_compl] at *
  exacts [s.pairwise a b n, d.mono (s.subset k a) (s'.subset l b), d.symm.mono (s'.subset k a) (s.subset l b), s'.pairwise a b n]

theorem nice_pair (C : CoinSiteAssignment Ω I) (s : w.IsStable) (s' : w'.IsStable) (J θ) (m : ℕ) : ∀ᶠ N in atTop, ∀ D D' : Datum Ω I I,
    D.Nice C (w.mul (single ∅) J) (-(π / 2)) J ∅ N → D'.Nice C w' θ Jᶜ ∅ N → D.v = D'.v → Disjoint D.Z D'.Z → Disjoint (D.Z ∪ D'.Z) C.all →
      (pair D D' J).Nice C (w.real.mul w' J) θ univ ∅ m := by
  obtain ⟨M, b⟩ := Finite.exists_le (w.mul (single ∅) J · |>.1); obtain ⟨M', b'⟩ := Finite.exists_le (w' · |>.1)
  filter_upwards [eventually_ge_atTop m, (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
    ((M' / C.unit (Jᶜ ∪ ∅) + M / C.unit (J ∪ ∅)) * (2 * (m + 1) + 1) ^ Fintype.card I + 1)).eventually_le_const ((mul_zero _).trans_lt (m.one_div_pos_of_nat (α := ℝ)))]
    with N l z D D' ⟨so, on, v, T, n, o, t⟩ ⟨so', on', v', T', n', o', t'⟩ e d c
  have sm := n'.small
  replace n' : D'.K.Near T' v (N + 1) (1 / (N + 1)) := by
    have : pos (Λ := I) v = pos v' := by ext j l; rw [n.vol, n'.vol] at e; rw [pos, pos, congrFun e l]
    exact ⟨n'.near.1, this ▸ n'.near.2, this ▸ n'.near.3⟩
  have oc : T.Only (↑Jᶜ)ᶜ := by simpa
  refine ⟨sound_pair so so' e d c, ⟨fun {a} h => by simp [show a = 0 from funext (h · (by simp))], fun h => by rw [funext (h · (by simp))]⟩, v, .mul o' oc,
    ⟨l.trans_lt n.lt, n.vol, abs_max_le_max_abs_abs.trans ((max_le n.small sm).trans (by gcongr)), by simp [so.coins, so'.coins],
      fun r k => (n'.exact (by grw [r, l]) k).mul (n.near.exact (by grw [r, l]) k) on' (by simpa), fun {j} r =>
      (near_mul o' oc (On.indep so'.on_kernel so.on_kernel d.symm) n' n.near (by grw [r, l]) ?_).trans z⟩, fun _ _ h => by simp [funext (h · (by simp))], fun S k => ?_⟩
  · rw [add_mul]; gcongr
    exacts [abs_le (table_le o' s' (by simp) b' t') r, abs_le (table_le o (s.mul J (.single _)) (by simp) b t) r, by bound]
  have x (n) := t (S ∩ J) n; have y := t' (S \ J) (k - round ((w (S ∩ J)).2 / π))
  have h (n) : T.h n (vertex (S ∩ J)) = T.h n (vertex S) := by simp only [Table.h, o (u := vertex (S ∩ J)) (u' := vertex S) (by simp +contextual [vertex])]
  have h' (n) : T'.h n (vertex (S \ J)) = T'.h n (vertex S) := by simp only [Table.h, o' (u := vertex (S \ J)) (u' := vertex S) (by simp +contextual [vertex])]
  have r (x : ℝ) : ⌊(x + π / 2) / π⌋ = round (x / π) := by rw [round_eq]; congr 1; field
  simp only [sdiff_eq_empty_iff_subset.2 (inter_subset_right (s₁ := S)), ite_true, h, CoinSiteAssignment.table, Weight.mul, single, inter_assoc, inter_self, mul_one, add_zero, ← sub_sub,
    sub_neg_eq_add, bump_sub, r, sin_add_pi_div_two, sdiff_inter_self_right] at x
  rw [ite_eq_left (by simp), h', show Jᶜ \ (S \ J) = Jᶜ \ S by ext; simp +contextual, CoinSiteAssignment.table] at y
  have dj : Disjoint (J \ S) (Jᶜ \ S) := disjoint_compl_right.mono sdiff_subset sdiff_subset
  rw [ite_eq_left (by simp), show univ \ S = J \ S ∪ Jᶜ \ S by rw [← union_sdiff_distrib, union_compl], card_union_of_disjoint dj, CoinSiteAssignment.table,
    show C.unit (_ ∪ _) = C.unit (J \ S) * C.unit (Jᶜ \ S) from prod_union dj, show C.unit S = C.unit (S ∩ J) * C.unit (S \ J) from (prod_inter_mul_prod_sdiff ..).symm]
  simp only [Weight.mul, real]
  generalize round ((w (S ∩ J)).2 / π) = a at x y ⊢
  have p : (Table.mul o' oc).h (k + (#(J \ S) + #(Jᶜ \ S) : ℕ)) (vertex S) = T.h (a + #(J \ S)) (vertex S) * T'.h (k - a + #(Jᶜ \ S)) (vertex S) := by
    by_cases q : a = T.deg (vertex S) - #(J \ S)
    · simp [Table.h, Table.mul, q, mul_comm]; exact if_congr (by omega) rfl rfl
    · have := x (T.deg (vertex S) - #(J \ S))
      simp [q, Table.h, (C.unit_pos _).ne'] at this; simp [Table.h, Table.mul, this]
  rw [p, mul_mul_mul_comm (C.unit _), ← x, ← y, ite_eq_left rfl]; push_cast; ring_nf

end SteinbergForms.Descent.Shadow.Nice
