import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.CoordinateRanks
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.AdmissibleOperators

noncomputable section
namespace Maass.Legs.Polys
open GaussianFoundations Polynomial Finset Filter Topology Exact
open Blocks.Jet (Short Tame TamePoly)
open scoped Classical
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} (T : Polys 𝓜)
  {A B E : τ → F[X] → F[X]} {P Q : τ → F[X]} {x : Unit → L.M} {Y : L.Sub Unit} {s t : ℝ} {k : τ → ℕ} {a : F} {d : F →₀ ℝ}

abbrev len (i : τ) : ℕ := Fintype.card (T.ι i)

theorem len_poly : τ.Poly T.len := poly_of_tendsto T.tendsto

theorem countable : T.sites.Countable := T.chart.sites.countable_toSet

def coord (i) (u : T.ι i) : F[X] →ₗ[F] F := ∑ n ∈ range (T.len i), T.inverse.choose i u n • lcoeff F n

theorem expand : ∀ᶠ i in τ.𝒰, ∀ p : F[X], p.natDegree < T.len i → ∑ u, T.coord i u p • T.poly i u = p := by
  filter_upwards [T.inverse.choose_spec.2] with i h p l
  simp only [coord, LinearMap.sum_apply, sum_smul]
  rw [Finset.sum_comm]; refine (sum_congr rfl fun n m => ?_).trans (as_sum_range' p _ l).symm
  simp [← smul_X_eq_monomial, ← h n (mem_range.1 m), Finset.smul_sum, smul_smul, mul_comm]

def toMonomials (i) : Matrix (T.ι i) (T.ι i) F := .of fun u v => (T.poly i v).coeff (Fintype.equivFin _ u)
def ofMonomials (i) : Matrix (T.ι i) (T.ι i) F := .of fun u v => T.inverse.choose i u (Fintype.equivFin _ v)

theorem coord_eq (i u p) : T.coord i u p = ∑ v, T.ofMonomials i u v * p.coeff (Fintype.equivFin _ v) := by
  simp [coord, ofMonomials, sum_range, ← (Fintype.equivFin (T.ι i)).sum_comp]

theorem to_mul_of : ∀ᶠ i in τ.𝒰, T.toMonomials i * T.ofMonomials i = 1 := T.inverse.choose_spec.2.mono fun i h => Matrix.ext fun u v => by
  simpa [toMonomials, ofMonomials, Matrix.mul_apply, Matrix.one_apply, Fin.val_inj, mul_comm] using
    congr(coeff $(h _ (Fintype.equivFin _ v).2) (Fintype.equivFin _ u))

theorem exists_tame : ∃ S : τ → Prop, (∀ᶠ i in τ.𝒰, S i) ∧ ∀ ⦃σ : Type⦄ (e : σ → τ), (∀ s, S (e s)) → ∀ u : ∀ s, T.ι (e s),
    (TamePoly (fun s => τ.N (e s)) fun s => T.poly _ (u s)) ∧ ∀ {p}, TamePoly (fun s => τ.N (e s)) p → Tame (fun s => τ.N (e s)) fun s => T.coord _ (u s) (p s) := by
  obtain ⟨⟨S, m, h⟩, ⟨S', m', h'⟩, c, l⟩ := And.intro (tame_of_admissible T.admissible) (And.intro (tame_of_admissible T.inverse.choose_spec.1) (exists_le_mul T.tendsto))
  refine ⟨_, m.and (m'.and l), fun σ e g u => ?_⟩
  have short : Short (fun s => τ.N (e s)) fun s => T.len (e s) := ⟨c, fun s => (g s).2.2.trans (by gcongr; simp [Blocks.size_eq])⟩
  refine ⟨⟨short.mono fun _ => (T.degree_lt ..).le, h (fun s : σ × ℕ => e s.1) (fun _ => (g _).1) (·.2) (u ·.1)⟩, fun t => ?_⟩
  simp only [coord, LinearMap.sum_apply]
  exact .sum short fun f j _ => (h' (fun s => e (f s)) (fun _ => (g _).2.1) (fun s => u (f s)) j).mul (t.comp f).coeff

def mat (A : τ → F[X] → F[X]) (i) : Matrix (T.ι i) (T.ι i) F := .of fun u v => T.coord i u (A i (T.poly i v))

def op (A : τ → F[X] → F[X]) : L.Map Unit Unit := Exact.op 𝓜 T.chart (T.mat A)

def whole : L.Sub Unit := (Exact.op 𝓜 T.chart fun _ => 1).range

theorem admissible_mat (h : IsOp A) : Adic.Admissible (T.mat A) :=
  let ⟨_, m, t⟩ := T.exists_tame; admissible_of_tame m fun _ e g u v => (t e g u).2 (h.2 e (t e g v).1)

theorem mat_id : ∀ᶠ i in τ.𝒰, T.mat (fun _ p => p) i = 1 := T.to_mul_of.mono fun _ h => (Matrix.ext fun _ _ => T.coord_eq ..).trans (mul_eq_one_comm.1 h)

theorem mat_mul {i} (h : IsLinearMap F (A i)) (m : Matrix (T.ι i) (T.ι i) F) (u v) : (T.mat A i * m) u v = T.coord i u (A i (∑ w, m w v • T.poly i w)) := by
  rw [← h.mk'_apply, map_sum, map_sum]; simp [mat, Matrix.mul_apply, mul_comm]

theorem op_congr (h : IsOp A) (e : ∀ᶠ i in τ.𝒰, ∀ p, A i p = B i p) : T.op A = T.op B :=
  Exact.op_congr _ _ (e.mono fun i e => by simp [mat, e]) (T.admissible_mat h)

theorem op_op (h : IsOp A) (h' : IsOp B) (e : ∀ᶠ i in τ.𝒰, ∀ p : F[X], p.natDegree < T.len i → (B i p).natDegree < T.len i ∧ A i (B i p) = E i p) (x) :
    T.op A (T.op B x) = T.op E x := by
  rw [op, op, Exact.op_op _ _ (T.admissible_mat h) (T.admissible_mat h'),
    Exact.op_congr (b := T.mat E) _ _ ?_ ((T.admissible_mat h).mul (T.admissible_mat h') T.len_poly), op]
  filter_upwards [e, T.expand] with i e k
  ext u v; obtain ⟨l, e⟩ := e _ (T.degree_lt i v)
  rw [T.mat_mul (h.1 i)]; simp only [mat, Matrix.of_apply, k _ l, e]

@[simp] theorem op_zero : T.op (fun _ _ => 0) = 0 := by rw [op, ← Exact.op_zero 𝓜 T.chart]; congr 1; ext; simp [mat]

theorem op_sub (h : IsOp A) (h' : IsOp B) : (T.op fun i p => A i p - B i p) = T.op A - T.op B := by
  rw [eq_sub_iff_add_eq, op, op, ← op_add _ _ (T.admissible_mat (h.sub h')) (T.admissible_mat h')]; exact congrArg _ (by ext; simp [mat])

theorem act_mem_whole {m} (h : Adic.Admissible m) (x) : Exact.op 𝓜 T.chart m x ∈ T.whole :=
  Lin.Map.mem_image.2 ⟨Exact.op 𝓜 T.chart m x, trivial, by simp [Exact.op_op, h]⟩

theorem op_mem_whole (h : IsOp A) (x) : T.op A x ∈ T.whole := T.act_mem_whole (T.admissible_mat h) x

theorem op_id (h : x ∈ T.whole) : T.op (fun _ p => p) x = x := by
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h
  simp [op, Exact.op_congr 𝓜 T.chart T.mat_id (T.admissible_mat .id), Exact.op_op]

theorem op_mem (h : IsOp A) (o : On T.sitesᶜ Y) (m : x ∈ Y) : T.op A x ∈ Y := Exact.op_mem _ _ (T.admissible_mat h) o m

theorem on_op (h : IsOp A) : (On T.sites).HasMap (T.op A) := 𝓜.on_act _ (T.admissible_mat h)

theorem on_whole : On T.sites T.whole := (𝓜.on_act _ .one).image (Class.top _)

def rem (Q : τ → F[X]) : L.Map Unit Unit := T.op fun i p => p %ₘ Q i

theorem op_rem (h : IsOp A) (q : IsModulus Q t) (e : ∀ᶠ i in τ.𝒰, ∀ p, A i (p %ₘ Q i) = E i p) (x) : T.op A (T.rem Q x) = T.op E x :=
  T.op_op h q.op (e.mono fun _ e p l => ⟨natDegree_modByMonic_le_left.trans_lt l, e p⟩) x

theorem rem_rem_of_le (p : IsModulus P s) (q : IsModulus Q t) (l : ∀ᶠ i in τ.𝒰, (Q i).natDegree ≤ (P i).natDegree) (x) : T.rem P (T.rem Q x) = T.rem Q x :=
  T.op_rem p.op q (l.mono fun i => mod_mod_of_le (p.1 i) (q.1 i)) x

theorem rem_rem_of_dvd (p : IsModulus P s) (q : IsModulus Q t) (l : ∀ᶠ i in τ.𝒰, P i ∣ Q i) (x) : T.rem P (T.rem Q x) = T.rem P x :=
  T.op_rem p.op q (l.mono fun i => mod_mod_of_dvd (p.1 i)) x

theorem rem_mul (p : IsModulus P s) (q : IsModulus Q t) (c : Coprime P Q) (h : T.rem P x = 0) (h' : T.rem Q x = 0) : T.rem (fun i => P i * Q i) x = 0 := by
  obtain ⟨U, V, u, v, c⟩ := c
  have r := p.mul q
  have a := r.op.comp (.mul (v.mul q.tame))
  have b := r.op.comp (.mul (u.mul p.tame))
  have e := T.op_rem a p (.of_forall fun i f => modByMonic_eq_of_dvd_sub (p₂ := V i * Q i * f) (r.1 i)
    ⟨-V i * (f /ₘ P i), by rw [modByMonic_eq_sub_mul_div]; ring⟩) x
  have e' := T.op_rem b q (.of_forall fun i f => (modByMonic_eq_of_dvd_sub (p₂ := f - V i * Q i * f) (r.1 i)
    ⟨-U i * (f /ₘ Q i), by rw [modByMonic_eq_sub_mul_div]; linear_combination f * c i⟩).trans (sub_modByMonic ..)) x
  simpa [T.op_sub r.op a, ← e, h, h'] using! e'.symm

def cut (a : F) (t : ℝ) : L.Map Unit Unit := T.rem fun i => (X - C a) ^ ⌊t * τ.N i⌋₊

theorem _root_.Maass.Legs.Exact.modulus (a : F) (t : ℝ) : IsModulus (fun i : τ => (X - C a) ^ ⌊t * τ.N i⌋₊) (max t 0) := .pow a (.floor' t)

theorem cut_mem (a t) (o : On T.sitesᶜ Y) (m : x ∈ Y) : T.cut a t x ∈ Y := T.op_mem (modulus a t).op o m
theorem cut_mem_whole (a t x) : T.cut a t x ∈ T.whole := T.op_mem_whole (modulus a t).op x
theorem on_cut (a t) : (On T.sites).HasMap (T.cut a t) := T.on_op (modulus a t).op

@[simp] theorem cut_zero (a) : T.cut a 0 = 0 := by simp [cut, rem]

theorem cut_cut (a) (l : s ≤ t) (x) : T.cut a s (T.cut a t x) = T.cut a s x :=
  T.rem_rem_of_dvd (modulus ..) (modulus ..) (.of_forall fun _ => pow_dvd_pow _ (by gcongr)) x

theorem rem_prod (h : ∀ a, T.cut a (d a) x = 0) (S : Finset F) : T.rem (fun i => ∏ a ∈ S, (X - C a) ^ ⌊d a * τ.N i⌋₊) x = 0 := by
  induction S using Finset.cons_induction with
  | empty => simp [rem]
  | cons a S n k =>
    simp only [prod_cons]
    exact T.rem_mul (modulus ..) (.prod fun _ => modulus ..) (coprime_prod (fun _ => (modulus ..).tame) fun b m =>
      coprime_pow (isCoprime_of_ne (ne_of_mem_of_not_mem m n).symm) (IsLen.floor' _).1 (IsLen.floor' _).1) (h a) k

theorem mem_K : x ∈ T.K d ↔ x ∈ T.whole ∧ ∀ a, T.cut a (d a) x = 0 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · suffices ∀ a, T.K d ≤ T.whole ⊓ (T.cut a (d a)).ker from ⟨(this 0 h).1, fun a => by simpa using (this a h).2⟩
    refine fun a => iSup₂_le fun m b => iSup_le fun e => Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ⟨T.act_mem_whole b x, Lin.Map.mem_preimage.2 ?_⟩
    have q := modulus (τ := τ) a (d a)
    have z i : T.mat (fun i p => p %ₘ (X - C a) ^ ⌊d a * τ.N i⌋₊) i * m i = 0 := by
      ext; rw [T.mat_mul (q.op.1 i), (modByMonic_eq_zero_iff_dvd (q.1 i)).2 (e ..)]; simp
    exact (Exact.op_op _ _ (T.admissible_mat q.op) b x).trans (by simp [z])
  have q (S : Finset F) := IsModulus.prod (S := S) fun a => modulus (τ := τ) a (d a)
  let m := T.mat fun i p => p - p %ₘ ∏ a ∈ d.support, (X - C a) ^ ⌊d a * τ.N i⌋₊
  have b : Adic.Admissible m := T.admissible_mat (IsOp.id.sub (q _).op)
  obtain ⟨S, g, e⟩ := T.expand.exists_mem
  have same : ∀ᶠ i in τ.𝒰, m i = if i ∈ S then m i else 0 := Eventually.mono g fun _ h => (ite_eq_left h).symm
  have le {m} b e : (𝓜.act (T.chart.kernel m)).range ≤ T.K d := le_iSup₂_of_le m b (le_iSup_of_le e le_rfl)
  refine le (b.congr same) (fun i v a => ?_) (Lin.Map.mem_image.2 ⟨x, trivial, ?_⟩)
  · split_ifs with g; swap; simp
    refine Dvd.dvd.trans ?_ ((dvd_sub_comm.1 (dvd_modByMonic_sub ..)).trans (e i g _ ?_).symm.dvd)
    · by_cases n : d a = 0; exacts [by simp [n], dvd_prod_of_mem (fun a => (X - C a) ^ ⌊d a * τ.N i⌋₊) (d.mem_support_iff.2 n)]
    · exact ((natDegree_sub_le ..).trans (max_le le_rfl natDegree_modByMonic_le_left)).trans_lt (T.degree_lt ..)
  · rw [← 𝓜.act_congr _ b (b.congr same) same]
    exact congr($(T.op_sub .id (q _).op) x).trans (congr($(T.op_id w) - $(T.rem_prod h _)).trans (sub_zero x))

@[simp] theorem K_zero : T.K 0 = T.whole := by ext; simp [mem_K]

theorem mem_K_single : x ∈ T.K (.single a t) ↔ x ∈ T.whole ∧ T.cut a t x = 0 :=
  T.mem_K.trans (and_congr_right' ⟨fun h => by simpa using h a, fun h b => by obtain rfl | n := eq_or_ne a b <;> simp [*]⟩)

theorem K_single (a t) : T.K (.single a t) = T.whole ⊓ (T.cut a t).ker := by ext; simp [mem_K_single]

theorem K_le_whole (d) : T.K d ≤ T.whole := fun _ h => (T.mem_K.1 h).1

theorem K_anti : Antitone T.K := fun _ _ l x => by
  simp only [mem_K]; exact .imp_right fun h a => by rw [← T.cut_cut a (l a), h, map_zero]

theorem K_sup (d e) : T.K (d ⊔ e) = T.K d ⊓ T.K e := (T.K_anti.map_sup_le d e).antisymm fun x => by
  simp only [Lin.Sub.mem_inf, mem_K, Finsupp.sup_apply]; grind

theorem on_K (d) : On T.sites (T.K d) := on_iSup fun _ => on_iSup fun h => on_iSup fun _ => (𝓜.on_act _ h).image (Class.top _)

theorem sub_cut_mem (h : x ∈ T.whole) (a t) : x - T.cut a t x ∈ T.K (.single a t) :=
  T.mem_K_single.2 ⟨sub_mem h (T.cut_mem_whole ..), by simp [cut_cut]⟩

theorem mem_K_sup (o : On T.sitesᶜ Y) (h : x ∈ T.whole) : x ∈ T.K (.single a t) ⊔ Y ↔ T.cut a t x ∈ Y := by
  refine Lin.Sub.mem_sup.trans ⟨?_, fun m => ⟨_, T.sub_cut_mem h a t, _, m, sub_add_cancel ..⟩⟩
  rintro ⟨y, m, z, n, rfl⟩; simpa [(T.mem_K_single.1 m).2] using T.cut_mem a t o n

theorem mem_sols {X : Marked F L} (o : ∀ b, On T.sitesᶜ (X b)) : x ∈ T.sols X s ↔ x ∈ T.whole ∧ ∀ b, T.cut b s x ∈ X b := by
  simp only [sols, K_zero, Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf]
  exact and_congr_right fun w => forall_congr' fun b => by by_cases e : X b = ⊤ <;> simp [T.mem_K_sup (o b) w, e]

end Maass.Legs.Polys
