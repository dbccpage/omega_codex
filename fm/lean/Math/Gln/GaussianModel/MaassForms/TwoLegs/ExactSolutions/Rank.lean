import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.FrameAction

noncomputable section
namespace Maass.Legs.Polys
open GaussianFoundations Polynomial Finset Filter Topology Exact
open scoped Classical
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} (T : Polys 𝓜)
  {A : τ → F[X] → F[X]} {P Q : τ → F[X]} {x : Unit → L.M} {Y : L.Sub Unit} {s t η D : ℝ} {k : τ → ℕ} {a b : F}

def low (t : ℝ) : L.Sub Unit := (T.cut 0 t).range

theorem on_low (t) : On T.sites (T.low t) := (T.on_cut ..).image (Class.top _)

theorem rk_whole : rk T.whole = T.unit * T.width := by simp [unit, T.width_pos.ne']

theorem unit_pos : 0 < T.unit := div_pos ((rk_nonneg _).lt_of_ne' fun h => T.ne_zero <| Lin.Map.ext fun x =>
  (T.K_zero ▸ rk_eq_zero.1 h).le (T.act_mem_whole .one x)) T.width_pos

theorem range_rem_le (p : IsModulus P s) (q : IsModulus Q t) (l : ∀ᶠ i in τ.𝒰, (Q i).natDegree ≤ (P i).natDegree) : (T.rem Q).range ≤ (T.rem P).range :=
  Lin.Map.image_le_iff.2 fun x _ => by simpa using ⟨_, T.rem_rem_of_le p q l x⟩

theorem rk_rem (q : IsModulus Q t) : rk (T.rem Q).range = T.unit * min T.width t := by
  have p := IsModulus.pow (0 : F) q.len
  let S i : Finset (T.ι i) := {u | Fintype.equivFin _ u < (Q i).natDegree}
  have c := admissible_coords (F := F) S
  have a : Adic.Admissible T.toMonomials := T.admissible.submatrix (fun i u => Fintype.equivFin (T.ι i) u) fun _ => id
  have b : Adic.Admissible T.ofMonomials := T.inverse.choose_spec.1.submatrix (fun _ => id) fun i u => Fintype.equivFin (T.ι i) u
  have e : (T.mat fun i p => p %ₘ (X - C 0) ^ (Q i).natDegree) = fun i => T.ofMonomials i * (coords F (S i) * T.toMonomials i) := by
    ext i u v; rw [Matrix.mul_apply]; simp only [mat, div_mod_pow]; simp [coord_eq, coords, S, toMonomials, -map_sum]
  have le {a b c} (h : Adic.Admissible a) (h' : Adic.Admissible b) (k : Adic.Admissible c) :=
    (rk_mul_le 𝓜 T.chart h (h'.mul k T.len_poly)).trans (rk_mono (range_mul_le _ _ h' k))
  have ge := le a (b.mul (c.mul a T.len_poly) T.len_poly) b
  rw [← Exact.op_congr _ _ (T.to_mul_of.mono fun i h => by simp only [mul_assoc, h]; simp [← mul_assoc, h]) c] at ge
  rw [(T.range_rem_le p q (by simp)).antisymm (T.range_rem_le q p (by simp)), rem, op, e, (le b c a).antisymm ge]
  refine (tendsto_nhds_unique (tendsto_coords 𝓜 T.chart S) ((((T.tendsto.min q.len.2).div T.tendsto T.width_pos.ne').const_mul (rk T.whole)).congr
    fun i => ?_)).trans (by have := T.width_pos; rw [rk_whole]; field)
  rw [top_eq, card_equiv (t := {u : Fin _ | u.1 < (Q i).natDegree}) (Fintype.equivFin (T.ι i)) (by simp [S]), Fin.card_filter_val_lt, Pi.div_apply,
    min_div_div_right (by simp), div_div_div_cancel_right₀ (mod_cast (τ.N_pos i).ne'), Nat.cast_min, whole]

theorem rk_low (p : 0 ≤ t) (l : t ≤ T.width) : rk (T.low t) = T.unit * t := (T.rk_rem (modulus 0 t)).trans (by simp [p, l])

theorem range_rem (q : IsModulus Q t) : (T.rem Q).range = T.low t := by
  have p := IsModulus.pow (0 : F) (.floor (τ := τ) q.len.nonneg)
  have e := (T.rk_rem p).trans (T.rk_rem q).symm
  obtain l | l := τ.𝒰.eventually_or.1 (.of_forall fun i => le_total (Q i).natDegree ((X - C (0 : F)) ^ ⌊t * τ.N i⌋₊).natDegree)
  exacts [eq_of_le_of_rk_le (T.range_rem_le p q l) e.le, (eq_of_le_of_rk_le (T.range_rem_le q p l) e.ge).symm]

@[simp] theorem range_cut (a t) : (T.cut a t).range = T.low t := by
  apply le_antisymm <;> exact T.range_rem_le (modulus ..) (modulus ..) (by simp)

theorem cut_mem_low (a t x) : T.cut a t x ∈ T.low t := T.range_cut a t ▸ Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩

theorem rem_of_mem (q : IsModulus Q t) (h : x ∈ T.low t) : T.rem Q x = x := by
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (T.range_rem q ▸ h); exact T.rem_rem_of_le q q (by simp) x

theorem cut_of_mem (a) (h : x ∈ T.low t) : T.cut a t x = x := by
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (T.range_cut a t ▸ h); exact T.cut_cut a le_rfl x

theorem rem_pow (a : F) (h : IsLen k t) : (T.rem fun i => (X - C a) ^ k i) = T.cut a t := by
  have key {k l : τ → ℕ} (h : IsLen k t) (h' : IsLen l t) (le : ∀ᶠ i in τ.𝒰, k i ≤ l i) :
      (T.rem fun i => (X - C a) ^ k i) = T.rem fun i => (X - C a) ^ l i := Lin.Map.ext fun x =>
    (T.rem_rem_of_dvd (.pow a h) (.pow a h') (le.mono fun _ => pow_dvd_pow _) x).symm.trans
      (T.rem_of_mem (.pow a h) (T.range_rem (.pow a h') ▸ Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
  obtain l | l := τ.𝒰.eventually_or.1 (.of_forall fun i => le_total (k i) ⌊t * τ.N i⌋₊)
  exacts [key h (.floor h.nonneg) l, (key (.floor h.nonneg) h l).symm]

@[gcongr] theorem low_mono (l : s ≤ t) : T.low s ≤ T.low t := T.range_rem_le (modulus ..) (modulus ..) (.of_forall fun _ => by simp; gcongr)

theorem low_le_whole (t) : T.low t ≤ T.whole := fun _ h => T.cut_of_mem 0 h ▸ T.cut_mem_whole ..

@[simp] theorem low_width : T.low T.width = T.whole := eq_of_le_of_rk_le (T.low_le_whole _) (by rw [rk_whole, T.rk_low T.width_pos.le le_rfl])

@[simp] theorem low_zero : T.low 0 = ⊥ := by simp [low]

theorem image_low (a) (l : s ≤ t) : (T.cut a s).image (T.low t) = T.low s :=
  le_antisymm (T.range_cut a s ▸ Lin.Map.image_mono _ le_top) fun x h => Lin.Map.mem_image.2 ⟨x, T.low_mono l h, T.cut_of_mem a h⟩

theorem rk_K {d : F →₀ ℝ} (p : 0 ≤ d) : rk (T.K d) = T.unit * max (T.width - d.sum fun _ t => t) 0 := by
  have q := IsModulus.prod (S := d.support) fun a => .pow a (.floor (τ := τ) (p a))
  set Q := fun i : τ => ∏ a ∈ d.support, (X - C a) ^ ⌊d a * τ.N i⌋₊
  have e : T.whole ⊓ (T.rem Q).ker = T.K d := by
    ext x; simp only [mem_K, Lin.Sub.mem_inf, Lin.Map.mem_preimage, Lin.Sub.mem_bot]
    refine and_congr_right' ⟨fun h a => ?_, (T.rem_prod · _)⟩
    by_cases n : d a = 0; simp [n]
    rw [cut, ← T.rem_rem_of_dvd (modulus ..) q (.of_forall fun i => dvd_prod_of_mem (fun a => (X - C a) ^ ⌊d a * τ.N i⌋₊) (d.mem_support_iff.2 n)), h, map_zero]
  have r : (T.rem Q).image T.whole = (T.rem Q).range := le_antisymm (Lin.Map.image_mono _ le_top) <| T.range_rem q ▸ fun x h =>
    Lin.Map.mem_image.2 ⟨x, T.low_le_whole _ h, T.rem_of_mem q h⟩
  have := (T.rem Q).rk_exact T.whole
  rw [e, r, T.rk_rem q, rk_whole, ← eq_sub_iff_add_eq, ← mul_sub] at this
  rw [this, ← max_sub_sub_left, sub_self, max_comm, Finsupp.sum]

def shift (a : F) (η : ℝ) : L.Map Unit Unit := T.op fun i p => (X - C a) ^ ⌊η * τ.N i⌋₊ * p

variable (a) (d : 0 ≤ D) (p : 0 ≤ η) (l : D + η ≤ T.width)
include d p l

theorem shift_spec (h : x ∈ T.low D) : T.shift a η x ∈ T.low (D + η) ∧
    ∀ {A}, IsOp A → T.op A (T.shift a η x) = T.op (fun i p => A i ((X - C a) ^ ⌊η * τ.N i⌋₊ * p)) x := by
  let k i := min ⌊D * τ.N i⌋₊ (T.len i - ⌊η * τ.N i⌋₊)
  have len : IsLen k D := ⟨(IsLen.floor d).1.mono fun _ => min_le_left .., by
    convert (IsLen.floor d).2.min (T.tendsto.sub (T.tendsto.min (IsLen.floor p).2)) using 2 with i
    · rw [min_div_div_right (by simp), ← sub_div, min_div_div_right (by simp), ← Nat.cast_min, ← Nat.cast_sub (by simp), tsub_min, Nat.cast_min]
    · grind⟩
  have q := IsModulus.pow a len
  have g := IsModulus.pow a (.floor (τ := τ) p)
  have m := (IsOp.mul g.tame).comp q.op
  have e {A} (o : IsOp A) := T.rem_of_mem q h ▸ T.op_rem o q (.of_forall fun _ _ => rfl) x
  have deg i (f : F[X]) (l : f.natDegree < T.len i) : ((X - C a) ^ ⌊η * τ.N i⌋₊ * (f %ₘ (X - C a) ^ k i)).natDegree < T.len i := by
    by_cases z : (X - C a) ^ k i = 1; simpa [z] using l.pos
    have := natDegree_modByMonic_lt f (q.1 i) z
    refine natDegree_mul_le.trans_lt ?_
    have le : k i ≤ _ := min_le_right ..
    simp only [natDegree_pow, natDegree_X_sub_C] at this ⊢; omega
  rw [shift, e (.mul g.tame)]
  refine ⟨?_, fun o => (T.op_op o m (.of_forall fun i f l => ⟨deg i f l, rfl⟩) x).trans (e (o.comp (.mul g.tame))).symm⟩
  rw [add_comm, ← T.range_rem (g.mul q)]
  refine Lin.Map.mem_image.2 ⟨_, trivial, T.op_op (g.mul q).op m (.of_forall fun i f l => ⟨deg i f l, (modByMonic_eq_self_iff ((g.mul q).1 i)).2 ?_⟩) x⟩
  rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_left (degree_ne_bot.2 (g.1 i).ne_zero) (degree_modByMonic_lt _ (q.1 i))

theorem cut_shift (h : x ∈ T.low D) : T.cut a η (T.shift a η x) = 0 :=
  ((T.shift_spec a d p l h).2 (modulus a η).op).trans (by simp [self_mul_modByMonic ((modulus a η).1 _)])

theorem rk_shift (h : Y ≤ T.low D) : rk ((T.shift a η).image Y) = rk Y := by
  rw [← (T.shift a η).rk_exact Y, right_eq_add, rk_eq_zero, eq_bot_iff]
  intro x m
  have q := modulus (τ := τ) a η
  have e := (T.shift_spec a d p l (h m.1)).2 (A := fun i f => f /ₘ (X - C a) ^ ⌊η * τ.N i⌋₊) ⟨fun i => (divByMonicHom _).isLinear, q.div⟩
  simp only [mul_divByMonic_cancel_left _ (q.1 _), T.op_id (T.low_le_whole _ (h m.1)), Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 m.2), map_zero] at e
  exact e.symm

theorem image_shift : (T.shift a η).image (T.low D) = T.low (D + η) ⊓ (T.cut a η).ker := by
  refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x h => by simpa using ⟨(T.shift_spec a d p l h).1, T.cut_shift a d p l h⟩) ?_
  have := (T.cut a η).rk_exact (T.low (D + η))
  rw [T.image_low a (by linarith), T.rk_low p (by linarith), T.rk_low (by linarith) l] at this
  rw [T.rk_shift a d p l le_rfl, T.rk_low d (by linarith)]; linarith

theorem cut_shift_mem (h : x ∈ T.low D) (o : On T.sitesᶜ Y) (m : T.cut b t x ∈ Y) : T.cut b t (T.shift a η x) ∈ Y := by
  have q := modulus (τ := τ) b t
  have A := q.op.comp (.mul (modulus a η).tame)
  have e := T.op_rem (E := fun i f => ((X - C a) ^ ⌊η * τ.N i⌋₊ * f) %ₘ (X - C b) ^ ⌊t * τ.N i⌋₊) A q
    (.of_forall fun i f => modByMonic_eq_of_dvd_sub (q.1 i) (by rw [← mul_sub]; exact (dvd_modByMonic_sub ..).mul_left _)) x
  rw [cut, rem, (T.shift_spec a d p l h).2 q.op, ← e]; exact T.op_mem A o m

theorem cut_mem_of_shift (h : x ∈ T.low D) (o : On T.sitesᶜ Y) (n : a ≠ b) (m : T.cut b t (T.shift a η x) ∈ Y) : T.cut b t x ∈ Y := by
  obtain ⟨U, V, u, -, e⟩ := coprime_pow (τ := τ) (isCoprime_of_ne n) (IsLen.floor p).1 (IsLen.floor' t).1
  have q := modulus (τ := τ) b t
  have A := q.op.comp (.mul u)
  have := T.op_mem A o m
  rwa [cut, T.op_rem A q (.of_forall fun i f => modByMonic_eq_of_dvd_sub (q.1 i) (mul_sub (U i) _ f ▸ (dvd_modByMonic_sub ..).mul_left _)),
    (T.shift_spec a d p l h).2 A, T.op_congr (A.comp (.mul (modulus a η).tame))
      (.of_forall fun i f => modByMonic_eq_of_dvd_sub (p₂ := f) (q.1 i) ⟨-V i * f, by linear_combination f * e i⟩)] at this

end Maass.Legs.Polys
