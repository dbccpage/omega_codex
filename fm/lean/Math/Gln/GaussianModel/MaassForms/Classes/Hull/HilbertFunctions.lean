import Gln.GaussianModel.MaassForms.Classes.Hull.SectionCount
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι ι' : Type} {V : Product Ω ι} {s : Finset ι} {N N' A A' B M Q D : Ω.Sub Unit} {a b c : ι → ℝ} {i : ι}
  {Λ Λ' r : ℝ} {S : Set Site} {T : Frame Ω (V.curve i).G (V.curve i).P}

theorem Hull.exists_section (n : V.const M) (x : V.field B) (c : S.Countable) (o : On Sᶜ M) (o' : On Sᶜ B) :
    ∃ Q, V.const Q ∧ On Sᶜ Q ∧ Q ≤ M ∧ B ⊓ Q = ⊥ ∧ B ⊓ M ⊔ Q = M ∧ rk Q = exc M B := by
  obtain ⟨Q, q, l, z, e, r⟩ := V.rich.exists_compl_in (V.rich.swaps_iff_le_exchangeable.1 V.swaps x) n
  obtain ⟨g, f, k⟩ := exists_perm_off_family c (X := ![M, B]) (Fin.forall_fin_two.2 ⟨o, o'⟩) fun _ : Unit => Q
  have f₀ : perm g M = M := f 0
  have f₁ : perm g B = B := f 1
  exact ⟨perm g Q, V.const.perm_mem g q, k (), f₀ ▸ (perm g).mono l, by simpa [f₁] using congrArg (perm g ·) z,
    by simpa [f₀, f₁] using congrArg (perm g ·) e, by simpa⟩

@[simp] theorem hilbertOn_empty (N A : Ω.Sub Unit) (a) : V.hilbertOn ∅ N A a = exc N A := by simp [hilbertOn, excess_eq_rank_sub_rank_inf₂]

theorem hilbertOn_congr (e : N ⊓ A = N ⊓ A') : V.hilbertOn s N A a = V.hilbertOn s N A' a := by rw [hilbertOn, hilbertOn, e]

theorem hilbertOn_of_le (l : N ≤ A) : V.hilbertOn s N A a = 0 := by simp [hilbertOn, l]

section
variable (n : V.const N) (x : V.field A)
include n x

theorem hilbertOn_insert [DecidableEq ι] (h : i ∉ s) (m : T ∈ V.frames i) (w : T.width = a i) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A) :
    V.hilbertOn (insert i s) N A a = V.hilbertOn s (T.K 0 ⊓ N) ((V.var i).Γ T A) a / T.unit := by
  rw [hilbertOn, hilbertOn, sectionRankOn_insert h m w (by inside) o, sectionRankOn_insert h m w (by inside) (by apart), Γ_inf m (by inside) x o o',
    Γ_const m (by inside) o, sub_div, Lin.Sub.pow_unit, inf_comm N]

theorem hilbertOn_congr_width (e : ∀ i ∈ s, a i = b i) : V.hilbertOn s N A a = V.hilbertOn s N A b :=
  congrArg₂ (· - ·) (sectionRankOn_congr (by inside) e) (sectionRankOn_congr (by inside) e)

theorem hilbertOn_perm (g) : V.hilbertOn s (perm g N) (perm g A) a = V.hilbertOn s N A a := by
  rw [hilbertOn, ← GaussianFoundations.Hom.map_inf]; exact congrArg₂ _ (sectionRankOn_perm g (by inside)) (sectionRankOn_perm g (by inside))

theorem hilbertOn_nonneg : 0 ≤ V.hilbertOn s N A a := sub_nonneg.2 (sectionRankOn_mono (by inside) (by inside) inf_le_left)

theorem hilbertOn_eq : V.hilbertOn s N A a = room s a * rk N - V.sectionRankOn s (N ⊓ A) a := by rw [hilbertOn, sectionRankOn_const (by inside)]

theorem le_hilbertOn : room s a * exc N A ≤ V.hilbertOn s N A a := by grw [hilbertOn_eq n x, sectionRankOn_le (by inside), excess_eq_rank_sub_rank_inf₂, mul_sub]

theorem hilbertOn_submodular (n' : V.const N') (x' : V.field A') :
    V.hilbertOn s (N ⊔ N') (A ⊔ A') a + V.hilbertOn s (N ⊓ N') (A ⊓ A') a ≤ V.hilbertOn s N A a + V.hilbertOn s N' A' a := by
  have h := sectionRankOn_supermodular (V := V) (s := s) (a := a) (A := N ⊓ A) (B := N' ⊓ A') (by inside) (by inside)
  grw [inf_inf_inf_comm, sectionRankOn_mono (A := N ⊓ A ⊔ N' ⊓ A') (B := (N ⊔ N') ⊓ (A ⊔ A')) (by inside) (by inside) (by order)] at h
  simp (disch := inside) only [hilbertOn_eq]
  linear_combination h + room s a * rk_sup_add_inf N N'

theorem hilbertOn_sup_le (n' : V.const N') (x' : V.field A') : V.hilbertOn s (N ⊔ N') (A ⊔ A') a ≤ V.hilbertOn s N A a + V.hilbertOn s N' A' a :=
  (le_add_of_nonneg_right (hilbertOn_nonneg (by inside) (by inside))).trans (hilbertOn_submodular n x n' x')

theorem hilbertOn_mono (n' : V.const N') (x' : V.field A') (l : N ≤ N') (l' : N ⊓ A' ≤ A) : V.hilbertOn s N A a ≤ V.hilbertOn s N' A' a := by
  have h := sectionRankOn_supermodular (V := V) (s := s) (a := a) (A := N) (B := N' ⊓ A') (by inside) (by inside)
  grw [sectionRankOn_mono (A := N ⊔ N' ⊓ A') (B := N') (by inside) (by inside) (by order), sectionRankOn_mono (A := N ⊓ (N' ⊓ A')) (B := N ⊓ A) (by inside) (by inside) (by order)] at h
  unfold hilbertOn; linarith

theorem hilbertOn_le_add (n' : V.const N') (d : V.const D) (l : D ≤ A) : V.hilbertOn s N A a ≤ V.hilbertOn s N' A a + room s a * exc N (N' ⊔ D) := by
  have h := hilbertOn_sup_le (s := s) (a := a) n' x d x
  rw [sup_idem, hilbertOn_of_le l, add_zero] at h
  grw [← h, ← hilbertOn_mono (N := N ⊓ (N' ⊔ D)) (N' := N' ⊔ D) (by inside) x (by inside) x inf_le_right inf_le_right, hilbertOn_eq n x,
    hilbertOn_eq (by inside) x, excess_eq_rank_sub_rank_inf₂, sectionRankOn_mono (A := N ⊓ (N' ⊔ D) ⊓ A) (B := N ⊓ A) (by inside) (by inside) (by order)]
  linarith

theorem hilbertOn_inf_const (q : V.const Q) (d : Indep N Q) (d' : Indep A Q) : V.hilbertOn s (N ⊓ Q) A a = rk Q * V.hilbertOn s N A a := by
  rw [hilbertOn, hilbertOn, mul_sub, ← sectionRankOn_inf_pow (by inside) (by inside) d, ← sectionRankOn_inf_pow (by inside) (by inside) (by apart), Lin.Sub.pow_unit, inf_right_comm]

theorem hilbertOn_le_times (m : V.const M) (y : V.field B) (o : On S N) (o' : On S A) (k : On Sᶜ M) (k' : On Sᶜ B) :
    exc M B * V.hilbertOn s N A a ≤ V.hilbertOn s (N ⊓ M) (A ⊔ B) a := by
  obtain ⟨R, c, _, _⟩ := Sys.exists_sites N A
  obtain ⟨Q, q, _, l, z, -, r⟩ := exists_section (S := R ∩ S) m y (c.mono Set.inter_subset_left) (by apart) (by apart)
  rw [← r, ← hilbertOn_inf_const n x q (by apart) (by apart)]
  refine hilbertOn_mono (by inside) x (by inside) (by inside) (by gcongr) ?_
  rw [kernel_inf_sup (S := R ∩ S) (by apart) (by apart) (by apart) (by apart), inf_comm Q, z]; order

theorem concaveOn_hilbertOn [DecidableEq ι] (h : i ∈ s) (a) : ConcaveOn ℝ (.Ici 0) fun w => V.hilbertOn s N A (update a i w) := by
  obtain ⟨N', A', c, n', x', -, p, e⟩ := exists_sectionRankOn_eq (a := a) (A := N ⊓ A) h n (by inside) inf_le_left
  refine ((((concaveOn_id (convex_Ici 0)).smul (rk_nonneg N')).sub (((V.var i).convexOn_h0 (A := A') (by simpa)).subset (by simp)
    (convex_Ici 0))).smul (inv_nonneg.2 p.le)).congr fun w (q : 0 ≤ w) => ?_
  simp [hilbertOn, e w, (V.var i).h0_const (V.const_le_var i n'), q]; ring

theorem hilbertOn_le_prod (p : 1 ≤ c) (l : ∀ i, a i ≤ c i * b i) : V.hilbertOn s N A a ≤ (∏ i ∈ s, c i) * V.hilbertOn s N A b := by
  classical
  induction s using Finset.induction generalizing N A with
  | empty => simp
  | insert i s h ih =>
    have p₁ : 1 ≤ c i := p i
    trans c i * V.hilbertOn (insert i s) N A (update a i (b i))
    · obtain ⟨N', A', u, n', x', le, q, e⟩ := exists_sectionRankOn_eq (a := a) (A := N ⊓ A) (s.mem_insert_self i) n (by inside) inf_le_left
      have z {w} (l : w ≤ 0) : V.hilbertOn (insert i s) N A (update a i w) = 0 := by simp [hilbertOn, e w, (V.var i).h0_of_nonpos _ l]
      conv_lhs => rw [← update_eq_self i a]
      obtain k | k := le_or_gt (a i) 0
      · rw [z k]; exact mul_nonneg (by linarith) (hilbertOn_nonneg n x)
      have k' := (k.trans_le (l i)).le
      trans V.hilbertOn (insert i s) N A (update a i (c i * b i))
      · simp only [hilbertOn, (e _).1, (e _).2, ← sub_div, (V.var i).h0_const (V.const_le_var i n'), max_eq_left k.le, max_eq_left k']
        gcongr ?_ / _
        nlinarith [(V.var i).h0_le_add (A := A') (by simpa) (l i), rk_mono le, l i]
      · have := (concaveOn_hilbertOn n x (s.mem_insert_self i) a).2 k' (le_refl (0 : ℝ)) (inv_nonneg.2 (zero_le_one.trans p₁))
          (sub_nonneg.2 (inv_le_one_of_one_le₀ p₁)) (by simp)
        have c0 : 0 < c i := by linarith
        simpa [z le_rfl, c0.ne', inv_mul_le_iff₀ c0] using this
    obtain ⟨T, m, w, o, o', -⟩ := exists_frame₃ V i (b i) N A ⊥
    have := T.unit_pos
    grw [hilbertOn_insert n x h m w o o', hilbertOn_insert n x h m (by simpa) o o', hilbertOn_congr_width (b := a) (by inside) (by inside) (by grind),
      ih (by inside) (by inside), Finset.prod_insert h]
    ring_nf; rfl

theorem hilbertOn_mono_width (l : a ≤ b) : V.hilbertOn s N A a ≤ V.hilbertOn s N A b := by simpa using hilbertOn_le_prod n x (c := 1) le_rfl (by simpa using l ·)

end

theorem hilbertOn_restrict (f : ι' ↪ ι) (s : Finset ι') (n : V.const N) (x : V.fieldOn (.range f) A) :
    (V.restrict f).hilbertOn s N A (a ∘ f) = V.hilbertOn (s.map f) N A a := congrArg₂ _ (sectionRankOn_restrict f s (by inside)) (sectionRankOn_restrict f s (by inside))

theorem hilbertOn_subset [DecidableEq ι] {r : Finset ι} (l : r ⊆ s) (n : V.const N) (x : V.fieldOn r A) :
    V.hilbertOn s N A a = room (s \ r) a * V.hilbertOn r N A a := by
  rw [hilbertOn, hilbertOn, sectionRankOn_subset l (by inside), sectionRankOn_subset l (by inside), ← mul_sub]; congr!

theorem le_hullOn (h : ∀ B, V.fieldOn s B → r ≤ V.hilbertOn s N B a + Λ * exc B A) : r ≤ V.hullOn s N A a Λ :=
  have : Nonempty {B : Ω.Sub Unit // V.fieldOn s B} := ⟨⊤, Class.top _⟩
  le_ciInf fun B => h _ B.2

theorem le_mul_hullOn {t : ℝ} (p : 0 ≤ t) (h : ∀ B, V.fieldOn s B → r ≤ t * (V.hilbertOn s N B a + Λ * exc B A)) : r ≤ t * V.hullOn s N A a Λ := by
  have : Nonempty {B : Ω.Sub Unit // V.fieldOn s B} := ⟨⊤, Class.top _⟩
  rw [hullOn, Real.mul_iInf_of_nonneg p]; exact le_ciInf fun B => h _ B.2

variable (n : V.const N) (l : 0 ≤ Λ)
include n l

theorem hullOn_le (y : V.fieldOn s B) : V.hullOn s N A a Λ ≤ V.hilbertOn s N B a + Λ * exc B A :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun B => add_nonneg (hilbertOn_nonneg n (Hull.field_of_fieldOn B.2)) (mul_nonneg l (exc_nonneg ..))⟩ ⟨B, y⟩ le_rfl

theorem hullOn_le' (y : V.fieldOn s B) : V.hullOn s N A a Λ ≤ V.hilbertOn s N B a + Λ * exc (N ⊓ B) A :=
  (hullOn_le n l (B := N ⊓ B) (by inside)).trans_eq (by simp [hilbertOn])

theorem le_hullOn' (h : ∀ B, V.fieldOn s B → B ≤ N → r ≤ V.hilbertOn s N B a + Λ * exc B A) : r ≤ V.hullOn s N A a Λ :=
  le_hullOn fun B y => (h (N ⊓ B) (by inside) inf_le_left).trans (add_le_add (by simp [hilbertOn]) (by gcongr; simp))

theorem hullOn_nonneg : 0 ≤ V.hullOn s N A a Λ := le_hullOn fun _ y => add_nonneg (hilbertOn_nonneg n (by inside)) (mul_nonneg l (exc_nonneg ..))

theorem price_hullOn_le_mul_excess : V.hullOn s N A a Λ ≤ Λ * exc N A := by simpa [hilbertOn] using hullOn_le (s := s) (a := a) (A := A) n l (Hull.fieldOn_of_const n)

theorem hullOn_le_hilbertOn (x : V.fieldOn s A) : V.hullOn s N A a Λ ≤ V.hilbertOn s N A a := by simpa using hullOn_le (a := a) (A := A) n l x

theorem hullOn_empty : V.hullOn ∅ N A a Λ = rawHull V.const Λ N A :=
  le_antisymm (le_rawHull fun K k => by simpa using hullOn_le (s := ∅) (a := a) (A := A) (B := K) n l (by simpa))
    (le_hullOn fun B y => by simpa using rawHull_le l (by simpa using y))

theorem hullOn_le_add (A A' : Ω.Sub Unit) : V.hullOn s N A a Λ ≤ V.hullOn s N A' a Λ + Λ * exc (N ⊓ A') A := by
  refine sub_le_iff_le_add.1 (le_hullOn' n l fun B y le => ?_)
  grw [hullOn_le n l y, excess_triangle₄ B (N ⊓ A') A, Hulls.excess_inf_right_of_le₂ le]; linarith

theorem hullOn_congr (e : N ⊓ A = N ⊓ A') : V.hullOn s N A a Λ = V.hullOn s N A' a Λ :=
  le_antisymm ((hullOn_le_add n l A A').trans_eq (by simp [← e])) ((hullOn_le_add n l A' A).trans_eq (by simp [e]))

theorem hullOn_mono (n' : V.const N') (h : N ≤ N') (w : a ≤ b) (l' : Λ ≤ Λ') : V.hullOn s N A a Λ ≤ V.hullOn s N' A b Λ' := le_hullOn fun B y => by
  have := exc_nonneg B A
  grw [hullOn_le n l y, hilbertOn_mono (A' := B) n (by inside) n' (by inside) h inf_le_right, hilbertOn_mono_width n' (by inside) w, l']

theorem hullOn_le_prod (p : 1 ≤ c) (h : ∀ i, a i ≤ c i * b i) : V.hullOn s N A a ((∏ i ∈ s, c i) * Λ) ≤ (∏ i ∈ s, c i) * V.hullOn s N A b Λ := by
  have q : 0 ≤ ∏ i ∈ s, c i := Finset.prod_nonneg fun i _ => zero_le_one.trans (p i)
  refine le_mul_hullOn q fun B y => ?_
  grw [hullOn_le n (by positivity) y, hilbertOn_le_prod n (by inside) p h]; linarith

theorem hullOn_perm (g) : V.hullOn s (perm g N) (perm g A) a Λ = V.hullOn s N A a Λ := by
  have h {N A : Ω.Sub Unit} (n : V.const N) g : V.hullOn s (perm g N) (perm g A) a Λ ≤ V.hullOn s N A a Λ := le_hullOn fun B y => by
    grw [hullOn_le (V.const.perm_mem g n) l (SubField.perm_mem _ g y), hilbertOn_perm n (by inside)]; simp
  exact (h n g).antisymm (by simpa using h (A := perm g A) (V.const.perm_mem g n) g⁻¹)

theorem hullOn_sup_le (n' : V.const N') : V.hullOn s (N ⊔ N') A a Λ ≤ V.hullOn s N A a Λ + V.hullOn s N' A a Λ := by
  refine sub_le_iff_le_add.1 (le_hullOn fun B y => sub_le_comm.1 (le_hullOn fun B' y' => ?_))
  grw [hullOn_le (B := B ⊔ B') (by inside) l (by inside), hilbertOn_sup_le n (by inside) n' (by inside), excess_sup_le₂]; linarith

theorem hullOn_inf_const (q : V.const Q) (d : Indep N Q) (d' : Indep A Q) : V.hullOn s (N ⊓ Q) A a Λ = rk Q * V.hullOn s N A a Λ := by
  obtain ⟨R, c, o, o', k⟩ : ∃ R : Set Site, R.Countable ∧ On R N ∧ On R A ∧ On Rᶜ Q := by
    obtain ⟨R, _, c, -, _, _, _⟩ := d.exists_countable; obtain ⟨R', _, c', -, _, _, _⟩ := d'.exists_countable
    exact ⟨_, c.union c', by apart, by apart, by apart⟩
  have h {Q : Ω.Sub Unit} (q : V.const Q) (k : On Rᶜ Q) : V.hullOn s (N ⊓ Q) A a Λ ≤ rk Q * V.hullOn s N A a Λ := by
    refine le_mul_hullOn (rk_nonneg _) fun B y => ?_
    obtain ⟨U, cu, _⟩ := exists_on Q
    obtain ⟨g, _, f, -, -, _, _⟩ := exists_perm_fresh c cu B
    have e : exc B A = exc (perm g B) (perm g A) := by simp
    rw [← hilbertOn_perm n (by inside) g, e, On.fixed o f, On.fixed o' f]
    replace y := SubField.perm_mem _ g y
    generalize perm g B = B at *
    grw [hullOn_le' (by inside) l y, hilbertOn_inf_const n (by inside) q (by apart) (by apart), show N ⊓ Q ⊓ B ≤ B ⊓ Q by order,
      excess_inf_eq_mul_rk₂ (S := R ∪ Uᶜ) (by apart) (by apart) (by apart)]
    linarith
  obtain ⟨Q', q', k', -, -, e, r⟩ := exists_section (M := ⊤) (Class.top _) (Hull.field_of_const q) c (by apart) k
  have := hullOn_sup_le (V := V) (s := s) (a := a) (A := A) (N := N ⊓ Q) (N' := N ⊓ Q') (by inside) l (by inside)
  rw [inf_top_eq] at e
  grw [← d.inf_sup (by apart), e, inf_top_eq, h q' k', r, excess_of_ge₂ le_top] at this
  exact (h q k).antisymm (by simp at this; linarith)

theorem hullOn_le_times (m : V.const M) (y : V.field B) (o : On S N) (o' : On S A) (k : On Sᶜ M) (k' : On Sᶜ B) :
    exc M B * V.hullOn s N A a Λ ≤ V.hullOn s (N ⊓ M) (A ⊔ B) a Λ := by
  obtain ⟨R, c, _, _⟩ := Sys.exists_sites N A
  obtain ⟨Q, q, _, le, z, -, r⟩ := exists_section (S := R ∩ S) m y (c.mono Set.inter_subset_left) (by apart) (by apart)
  rw [← r, ← hullOn_inf_const n l q (by apart) (by apart), hullOn_congr (A' := A ⊔ B) (by inside) l]
  · exact hullOn_mono (by inside) l (by inside) (by gcongr) le_rfl le_rfl
  · rw [kernel_inf_sup (S := R ∩ S) (by apart) (by apart) (by apart) (by apart), inf_comm Q, z]; simp [inf_right_comm]

omit l in
theorem concaveOn_hullOn : ConcaveOn ℝ (.Ici 0) (V.hullOn s N A a) := ⟨convex_Ici 0, fun x (p : 0 ≤ x) y (q : 0 ≤ y) u v hu hv e => le_hullOn fun B b => by
  simp only [smul_eq_mul]
  grw [hullOn_le n p b, hullOn_le n q b]; linear_combination V.hilbertOn s N B a * e⟩

end Maass.Product
