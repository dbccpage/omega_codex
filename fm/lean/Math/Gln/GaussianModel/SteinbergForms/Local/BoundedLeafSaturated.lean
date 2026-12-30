import Gln.GaussianModel.SteinbergForms.Local.AbsoluteValueTubes
import Gln.GaussianModel.SteinbergForms.Local.Kummer.Defs

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set MvPolynomial
open Kummer (box IsChart)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {S T α β : Type} {Y : Set S} {u : α → S → Cl} {n a : ℕ}

theorem Saturated.of_range {v : β → S → Cl} (h : Saturated Y u) (e : range u = range v) : Saturated Y v := by
  classical
  choose f F using fun a => e.le (mem_range_self a)
  choose g G using fun b => e.ge (mem_range_self b)
  refine ⟨fun b => G b ▸ h.le _, fun s ε p => ?_⟩
  obtain ⟨Q, r, H⟩ := h.near (s.image g) ε p
  refine ⟨Q.image (rename f) ∪ s.image fun b => X (f (g b)) - X b, ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, eval_rename, map_sub, eval_X, Function.comp_def, F, G, sub_eq_zero] at H ⊢
  exact ⟨⟨r, by simp⟩, fun w l k => (H _ (fun _ => l _) k.1).imp fun _ => .imp_right fun o b m => k.2 m ▸ o m⟩

variable {A : Subalgebra Cl (S → Cl)} {F : Filter T} {ψ : T → A → Cl}

variable (Y F ψ) in
structure Quasi : Prop where
  add (f g) : ∀ᶠ t in F, ψ t (f + g) = ψ t f + ψ t g
  mul (f g) : ∀ᶠ t in F, ψ t (f * g) = ψ t f * ψ t g
  const (c) : ∀ᶠ t in F, ψ t (algebraMap Cl A c) = c
  le {f : A} {c : Cl} : c ≠ 0 → (∀ y ∈ Y, ‖f.1 y‖ ≤ ‖c‖) → ∀ᶠ t in F, ‖ψ t f‖ ≤ ‖c‖

theorem aeval_val (x : β → A) (P : MvPolynomial β Cl) (y) : (aeval x P).1 y = eval (fun b => (x b).1 y) P :=
  comp_aeval_apply x ((Pi.evalAlgHom Cl _ y).comp A.val) P

theorem Quasi.aeval (h : Quasi Y F ψ) (x : β → A) (P : MvPolynomial β Cl) : ∀ᶠ t in F, ψ t (aeval x P) = eval (fun b => ψ t (x b)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using h.const c
  | add P Q a b => filter_upwards [a, b, h.add (P.aeval x) (Q.aeval x)] with t a b c; simp [a, b, c]
  | mul_X P i a => filter_upwards [a, h.mul (P.aeval x) (x i)] with t a c; simp [a, c]

theorem Quasi.eval_le (h : Quasi Y F ψ) (x : β → A) (P : MvPolynomial β Cl) {c : Cl} (z : c ≠ 0) (l : ∀ y ∈ Y, ‖eval (fun b => (x b).1 y) P‖ ≤ ‖c‖) :
    ∀ᶠ t in F, ‖eval (fun b => ψ t (x b)) P‖ ≤ ‖c‖ := by
  filter_upwards [h.aeval x P, h.le (f := P.aeval x) z (by simpa only [aeval_val])] with t e l using e ▸ l

theorem saturated_of_quasi (x : β → A) (d : IsMap A (ring fun b => (x b).1) Y Y id) (b : ∀ i, ∀ y ∈ Y, ‖(x i).1 y‖ ≤ 1)
    (H : ∀ (T : Type) (F : Filter T) ψ, Quasi Y F ψ → ∀ s : Finset β, ∀ ε > 0, ∀ᶠ t in F, ∃ y ∈ Y, ∀ i ∈ s, ‖(x i).1 y - ψ t (x i)‖ ≤ ε) :
    Saturated Y fun f : {f : A // ∀ y ∈ Y, ‖f.1 y‖ ≤ 1} => f.1.1 := by
  classical
  let G := {f : A // ∀ y ∈ Y, ‖f.1 y‖ ≤ 1}
  let F : Filter (G → Cl) := (⨅ (q : MvPolynomial G Cl) (_ : ∀ y ∈ Y, eval (·.1.1 y) q = 0), 𝓟 {w | eval w q = 0}) ⊓ 𝓟 {w | ∀ g, ‖w g‖ ≤ 1}
  have rel (p q : MvPolynomial G Cl) (e : ∀ y, eval (·.1.1 y) p = eval (·.1.1 y) q) : ∀ᶠ w in F, eval w p = eval w q :=
    mem_inf_of_left (mem_iInf_of_mem (p - q) (mem_iInf_of_mem (by simp [e]) (by simp [sub_eq_zero])))
  have int : ∀ᶠ w in F, ∀ g, ‖w g‖ ≤ 1 := mem_inf_of_right (mem_principal_self _)
  have sc {f : A} {c : Cl} (z : c ≠ 0) (l : ∀ y ∈ Y, ‖f.1 y‖ ≤ ‖c‖) : ∃ g : G, ∀ y, eval (·.1.1 y) (C c * X g) = f.1 y :=
    ⟨⟨c⁻¹ • f, fun y m => by simpa using inv_mul_le_one_of_le₀ (l y m) (norm_nonneg _)⟩, by simp [z]⟩
  have ex (f : A) : ∃ P : MvPolynomial G Cl, ∀ y, eval (·.1.1 y) P = f.1 y := by
    obtain ⟨M, p, l⟩ := (d.mem f f.2).1
    obtain ⟨c, o⟩ := NormedField.exists_lt_norm Cl M
    exact ⟨_, (sc (norm_pos_iff.1 (p.trans o)) fun y m => (norm_toC _).ge.trans ((l y m).trans o.le)).choose_spec⟩
  choose P e using ex
  have Q : Quasi Y F fun w f => eval w (P f) := by
    refine ⟨fun f g => by simpa using rel (P (f + g)) (P f + P g) (by simp [e]), fun f g => by simpa using rel (P (f * g)) (P f * P g) (by simp [e]),
      fun c => by simpa using rel (P (algebraMap _ _ c)) (C c) (by simp [e]), fun {f c} z l => ?_⟩
    obtain ⟨g, k⟩ := sc z l
    filter_upwards [rel _ _ fun y => (e f y).trans (k y).symm, int] with w a b
    grw [a, map_mul, eval_C, eval_X, norm_mul, b, mul_one]
  refine ⟨fun f => f.2, fun s ε p => ?_⟩
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt Cl p
  choose g m l using fun f : G => (d.mem f f.1.2).2 _ c0
  choose q E using fun f => exists_of_mem_ring (m f)
  choose t L L0 lip using fun f => exists_lipschitz (q f)
  obtain ⟨δ, D, δ0⟩ := ((s.eventually_all.2 fun f _ => Ioo_mem_nhdsGT (div_pos p (L0 f))).and self_mem_nhdsWithin).exists
  have near (f : G) : ∀ᶠ w in F, ‖eval (fun i => eval w (P (x i))) (q f) - w f‖ ≤ ε := by
    filter_upwards [Q.aeval x (q f), rel (P (aeval x (q f) - f)) (P (aeval x (q f)) - X f) (by simp [e]), Q.le (f := aeval x (q f) - f) (norm_pos_iff.1 c0)
      fun y m => by simpa only [← map_sub, norm_toC, Subalgebra.coe_sub, Pi.sub_apply, aeval_val, E, id] using l f y m] with w a b l
    simpa [a, b] using l.trans c1.le
  have : ∀ᶠ w in F, ∃ y ∈ Y, ∀ f ∈ s, ‖f.1.1 y - w f‖ ≤ ε := by
    filter_upwards [H _ F _ Q (s.biUnion t) δ δ0, s.eventually_all.2 fun f _ => near f,
      (s.biUnion fun f => t f ∪ (q f).vars).eventually_all.2 fun i _ => Q.le (f := x i) one_ne_zero (by simpa using b i)] with w ⟨y, m, k⟩ N I
    refine ⟨y, m, fun f o => ?_⟩
    let v (i) : Cl := if i ∈ t f ∪ (q f).vars then eval w (P (x i)) else 0
    have a := (lip f v fun i => by unfold v; split; exacts [by simpa using I i (Finset.mem_biUnion.2 ⟨f, o, ‹_›⟩), by simp]).2 _ (b · y m) δ (le_of_lt δ0)
      fun i j => by simpa [v, j] using k i (Finset.mem_biUnion.2 ⟨f, o, j⟩)
    rw [show eval v (q f) = eval (fun i => eval w (P (x i))) (q f) from eval₂Hom_congr' rfl (fun i j _ => by simp [v, j]) rfl] at a
    have b := (l f y m).trans c1.le
    rw [← map_sub, norm_toC, ← E] at b
    simpa using sub_le (add_le (a.trans ((le_div_iff₀' (L0 f)).1 (D f o).2.le)) (N f o)) b
  obtain ⟨R, fin, r, k⟩ := mem_biInf_principal.1 (eventually_inf_principal.1 this)
  exact ⟨fin.toFinset, by simpa using r, fun w l z => k (by simpa using z) l⟩

variable (n) in
def polyAlg : Subalgebra Cl (Shtuka Cl n → Cl) := Algebra.adjoin _ (range Shtuka.mono ∪ range fun (p : Fin n × Fin n) z => z.log p.1 p.2)

theorem mem_polyAlg {f} : f ∈ polyAlg n ↔ ∃ 𝕜, f ∈ Shtuka.Poly n 𝕜 := by
  refine ⟨fun m => Eventually.exists (f := atTop) ?_, fun ⟨𝕜, m⟩ => Algebra.adjoin_le (S := (polyAlg n).restrictScalars 𝕜.field) (Algebra.subset_adjoin (R := Cl)) m⟩
  induction m using Algebra.adjoin_induction with
  | mem f m => exact .of_forall fun _ => Algebra.subset_adjoin m
  | algebraMap c => exact (Coef.eventually_mem c).mono fun 𝕜 m => Subalgebra.algebraMap_mem _ (⟨c, m⟩ : 𝕜.field)
  | add _ _ _ _ a b => filter_upwards [a, b] with _ using add_mem
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ using mul_mem

theorem entry_mem_polyAlg (i j t) : (·.entry i j t) ∈ polyAlg n := Algebra.subset_adjoin (.inl ⟨.single j i t, funext fun z => by
  rw [Shtuka.mono, Fintype.prod_eq_single j fun _ e => by simp [e.symm], Fintype.prod_eq_single i fun _ e => by simp [e.symm]]; simp⟩)

theorem sq_le_inv : (ℓ : ℝ)⁻¹ ^ 2 < (ℓ : ℝ)⁻¹ := pow_lt_self_of_lt_one₀ inv_p_pos inv_p_lt one_lt_two

theorem exists_box_le (a : ℕ) : ∃ R < 1, ∀ x : Roots Cl, ‖x (ℓ ^ a) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 → ‖x‖ ≤ R :=
  let ⟨R, h, l⟩ := ((eventually_smul_bdd Cl inv_p_lt ((ℓ : ℚ_[ℓ]) ^ a)⁻¹).and self_mem_nhdsWithin).exists
  ⟨R, l, fun x o => inv_smul_smul₀ (pow_ne_zero a p_ne) x ▸ h _ ((apply_le_iff le_rfl).1 (o.trans sq_le_inv.le))⟩

theorem family_box {B : Subalgebra Cl (Shtuka Cl n → Cl)} {U} (l : U ⊆ box n a) (h : ∀ i j (k : ℕ), (·.entry i j ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) ∈ B) (i j) :
    Family B U fun z => up (z.entry i j) := by
  obtain ⟨R, o, b⟩ := exists_box_le a
  have b (z) (m : z ∈ U) : ‖up (z.entry i j)‖ ≤ R := (norm_up _).trans_le (b _ (l m i j))
  refine ⟨⟨R, o, b⟩, fun t => ?_⟩
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt ‖t‖ one_lt_p
  exact (family_of_levels o b (limits.of_mem (h i j k) fun _ _ => (Roots.norm_apply ..).le) e.le).2

theorem saturated_box : Saturated (box n a) (Subtype.val : Kummer.generators n a → _) := by
  let Z (k : ℕ) (i j) : polyAlg n := ⟨_, entry_mem_polyAlg i j ((ℓ : ℚ_[ℓ])⁻¹ ^ k)⟩
  let L (i j) : polyAlg n := ⟨(·.log i j), Algebra.subset_adjoin (.inr ⟨(i, j), rfl⟩)⟩
  let x := Sum.elim (fun p : ℕ × Fin n × Fin n => Z p.1 p.2.1 p.2.2) Empty.elim
  have fam := family_box (a := a) (B := ring fun b => (x b).1) le_rfl fun i j k => Algebra.subset_adjoin ⟨.inl (k, i, j), rfl⟩
  refine (saturated_of_quasi (Y := box n a) x (.adjoin (mapsTo_id _) ?_) (by simp [x, Z]) fun T F ψ Q s ε p => ?_).of_range ?_
  · rintro _ (⟨t, rfl⟩ | ⟨p, rfl⟩)
    · simp only [Shtuka.mono, map_prod]; exact limits.prod fun j _ => limits.prod fun i _ => limits.apply (fam i j) _
    · simpa [Shtuka.log] using limits.log (fam p.1 p.2)
  swap; · ext f; simp [Kummer.generators, mem_polyAlg, and_comm]
  obtain ⟨k, le⟩ := (s.toLeft.image Prod.fst).bddAbove
  set t := (ℓ : ℚ_[ℓ])⁻¹ ^ k
  have t0 : t ≠ 0 := pow_ne_zero _ (inv_ne_zero p_ne)
  have pw (x : Roots Cl) (m : ℕ) : x t ^ (m * ℓ ^ k) = x m := by simp [← apply_nat_mul, t, NeZero.ne]
  have pw' (x : Roots Cl) {m} (l : m ≤ k) : x t ^ ℓ ^ (k - m) = x ((ℓ : ℚ_[ℓ])⁻¹ ^ m) := by
    rw [← apply_nat_mul, Nat.cast_pow, pow_sub₀ _ p_ne l, mul_right_comm]; simp [t, NeZero.ne]
  obtain ⟨R, R1, bd⟩ := exists_box_le a
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt Cl (div_pos (lt_min p (pow_pos inv_p_pos 2)) (norm_pos_iff.2 t0))
  rw [lt_div_iff₀' (norm_pos_iff.2 t0), lt_min_iff] at c1
  obtain ⟨e, e0, e1⟩ := NormedField.exists_norm_lt Cl p
  obtain ⟨m, lg⟩ := exists_near_log Cl R1 c0
  obtain ⟨B, bt, B0, B1⟩ := ((eventually_smul_bdd Cl R1 t).and (Ioo_mem_nhdsLT inv_p_lt)).exists
  obtain ⟨d, d0, d1⟩ := exists_norm_btwn Cl (inv_p_pos.trans B0) B1
  have one (i j) : ∀ᶠ w in F, ∃ x : Roots Cl, log x = ψ w (L i j) ∧ ‖x (ℓ ^ a) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 ∧ ∀ m ≤ k, ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ m) - ψ w (Z m i j)‖ ≤ ε := by
    have ev (z) : (Z k i j).1 z = z.entry i j t := rfl
    filter_upwards [Q.eval_le ![Z k i j] (X 0 - 1) (norm_pos_iff.1 (inv_p_pos.trans (B0.trans d0))) fun z o => by
        simpa [ev] using ((apply_le_iff B0.le).2 (bt _ (bd _ (o i j)))).trans d0.le,
      Q.eval_le ![Z k i j] (X 0 ^ (ℓ ^ a * ℓ ^ k) - 1) (pow_ne_zero 2 (NeZero.ne (ℓ : Cl))) fun z o => by simpa [ev, pw] using o i j,
      Q.eval_le ![Z k i j, L i j] (C (m : Cl)⁻¹ * (X 0 ^ (m * ℓ ^ k) - 1) - X 1) (norm_pos_iff.1 c0) fun z o => by
        simpa [ev, pw, Algebra.smul_def, L, Shtuka.log] using lg _ (bd _ (o i j)),
      (finite_Iic k).eventually_all.2 fun m l => Q.eval_le ![Z k i j, Z m i j] (X 0 ^ ℓ ^ (k - m) - X 1) (norm_pos_iff.1 e0) fun z _ => by
        simp only [map_sub, map_pow, eval_X, Matrix.cons_val, ev, pw' _ l]; simp [Z]] with w h1 h2 h3 h4
    obtain ⟨x, E⟩ : ∃ x : Roots Cl, ψ w (Z k i j) = x t :=
      let ⟨x, e⟩ := exists_apply_one (c := ψ w (Z k i j)) (by simpa using h1.trans_lt d1); ⟨t⁻¹ • x, by simp [t0, e]⟩
    replace h2 : ‖x (ℓ ^ a) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 := by simpa [E, pw] using h2
    replace h3 : ‖t • (ψ w (L i j) - log x)‖ ≤ ‖t‖ * ‖c‖ := by rw [_root_.norm_smul]; gcongr; simpa [E, pw, Algebra.smul_def] using sub_le (lg x (bd x h2)) h3
    obtain ⟨y, y1, y2⟩ := exists_log (h3.trans_lt (c1.2.trans sq_le_inv))
    have N {b} (l : ‖b‖ ≤ ‖t‖) : ‖(x + t⁻¹ • y) b - x b‖ ≤ ‖t‖ * ‖c‖ := by
      grw [← norm_sub_apply, add_sub_cancel_left, apply_le _ l, Roots.smul_apply, inv_mul_cancel₀ t0, y2, h3]
    refine ⟨x + t⁻¹ • y, by simp [y1, t0], ?_, fun m l => ?_⟩
    · simpa using add_le ((N (b := ℓ ^ a) (by simpa [t] using (pow_le_one₀ (n := a) inv_p_pos.le inv_p_lt.le).trans (one_le_pow₀ one_lt_p.le))).trans c1.2.le) h2
    · simpa [E, pw' _ l] using add_le ((N (b := (ℓ : ℚ_[ℓ])⁻¹ ^ m) (by simpa [t] using pow_le_pow_right₀ one_lt_p.le l)).trans c1.1.le) ((h4 m l).trans e1.le)
  have mi (i i' j j') : ∀ᶠ w in F, ψ w (L i j) * ψ w (L i' j') = ψ w (L i j') * ψ w (L i' j) := by
    filter_upwards [Q.mul (L i j) (L i' j'), Q.mul (L i j') (L i' j)] with w a b
    rw [← a, ← b]; exact congrArg _ (Subtype.ext (funext fun z => z.minor ..))
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (one i), eventually_all.2 fun p : _ × _ × _ × _ => mi p.1 p.2.1 p.2.2.1 p.2.2.2] with w H mi
  choose z a b c using H
  refine ⟨⟨z, fun i i' j j' => by simpa only [a] using mi (i, i', j, j')⟩, b, ?_⟩
  rintro (p | ⟨⟨⟩⟩) m
  exact c _ _ _ (le (Finset.mem_image_of_mem _ (Finset.mem_toLeft.2 m)))

end SteinbergForms.Local
