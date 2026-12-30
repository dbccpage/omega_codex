import Gln.GaussianModel.Varieties.Transfer.Symmetry
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Module Filter Topology GaussianCohomology GaussianFoundations.Laurent
open Fintype (card)
variable {S : Blocks} {F R Λ J α ι κ ι' κ' : Type} [OpField F] [Ring Λ] [Norm Λ] [Neumann Λ] [Fintype J] [Fintype α] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  (φ : F →+* Λ) {f : J → α → Λ} {Y : J → Matrix ι κ F}

def pencil (f : J → α → Λ) (Y : J → Matrix ι κ F) : ℝ := mrank (of fun (p : α × ι) (q : J × κ) => φ (Y q.1 p.2 q.2) * f q.1 p.1)

theorem pencil_stack (n : ℕ) : (pencil φ f fun j => stack fun _ : Fin n => Y j) = n * pencil φ f Y := by
  let e (α β : Type) : α × Fin n × β ≃ Fin n × α × β := ⟨fun (a, v, b) => (v, a, b), fun (v, a, b) => (a, v, b), fun _ => rfl, fun _ => rfl⟩
  rw [← nsmul_eq_mul, ← Fin.sum_const, pencil, pencil, ← mrank_stack, ← mrank_submatrix (stack _) (e ..) (e ..)]
  congr 1; ext; simp [stack, e, apply_ite φ]

theorem eventually_mem {X : Type} (x : X) : ∀ᶠ s : Finset X in atTop, x ∈ s := (eventually_ge_atTop {x}).mono (by simp)

variable (α) in
theorem pencil_le {Y' : J → Matrix ι' κ' F} (G : Matrix ι ι' F) (H : J → Matrix κ' κ F) (e : ∀ j, Y j = G * Y' j * H j) :
    ∀ᶠ s : Finset F in atTop, ∀ f : J → α → Λ, (∀ x ∈ s, ∀ j a, Commute (φ x) (f j a)) → pencil φ f Y ≤ pencil φ f Y' := by
  classical
  filter_upwards [eventually_all.2 fun p : J × κ' × κ => eventually_mem (H p.1 p.2.1 p.2.2)] with s m f c
  replace c (j a x y) := (c _ (m (j, x, y)) j a).symm.eq
  refine le_trans (congrArg mrank ?_).le ((mrank_mul_le_left _ (stack fun j => (H j).map φ)).trans (mrank_mul_le_right (stack fun _ : α => G.map φ) _))
  ext; simp [e, mul_apply, stack, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, c]

variable (α Y) in
theorem exists_scale {p q : ℕ} [NeZero q] (l : p * pencil (.id F) (fun _ (_ : Unit) => 1) Y ≤ q) : ∃ y : J → F, ∀ᶠ s : Finset F in atTop,
    ∀ f : J → α → Λ, (∀ x ∈ s, ∀ j a, Commute (φ x) (f j a)) → q * mrank (of fun a j => φ (y j) * f j a) = p * pencil φ f Y := by
  classical
  obtain ⟨E, mul, sum, -⟩ := exists_matrix_units F (Fin q)
  obtain ⟨g, ap⟩ := exists_apart_copy E fun j a b => Y j a b
  replace ap (i k j a b) := (((((ap.apply i).apply k).symm.apply j).apply a).apply b).commute.eq
  replace mul (i j k l) : (g • E) i j * (g • E) k l = if j = k then (g • E) i l else 0 := by simp [← smul_mul', mul]
  replace sum : ∑ i, (g • E) i i = 1 := by simp [← Finset.smul_sum, sum]
  generalize g • E = E at *
  let Z (j) := stack fun _ : Fin p => (Y j).map (E 0 0 * ·)
  have key {Λ : Type} [Ring Λ] [Norm Λ] [Neumann Λ] (φ : F →+* Λ) (α : Type) [Fintype α] : ∀ᶠ s : Finset F in atTop,
      ∀ f : J → α → Λ, (∀ x ∈ s, ∀ j a, Commute (φ x) (f j a)) → q * pencil φ f Z = p * pencil φ f Y := by
    let P (ι : Type) : Matrix ι (Fin q × ι) F := of fun a b => if a = b.2 then E b.1 0 else 0
    let Q (ι : Type) : Matrix (Fin q × ι) ι F := of fun b a => if a = b.2 then E 0 b.1 else 0
    let W (j) := stack fun _ : Fin q => (Y j).map (E 0 0 * ·)
    have mul' (i j k l x) : E i j * (E k l * x) = if j = k then E i l * x else 0 := by simp [← mul_assoc, mul]
    filter_upwards [pencil_le α φ (Y := Y) (Y' := W) (P _) (fun _ => Q _) fun j => by
      ext; simp [P, Q, W, mul_apply, stack, Fintype.sum_prod_type_right, mul', mul_assoc, ap, ← Finset.sum_mul, sum],
      pencil_le α φ (Y := W) (Y' := Y) (Q _) (fun _ => P _) fun j => by ext; simp [P, Q, W, mul_apply, stack, mul', mul_assoc, ap]] with s a b f c
    rw [(a f c).antisymm (b f c), pencil_stack, pencil_stack]; ring
  have one := (key (.id F) Unit).exists.elim fun _ h => h (fun _ _ => 1) (by simp)
  obtain ⟨P, Q, e⟩ := exists_factor_of_mrank_le (D := (1 : Matrix Unit Unit F)) (((mul_le_iff_le_one_right (by simp [NeZero.pos])).1 (one.trans_le l)).trans (by simp))
  obtain ⟨P, Q, e⟩ : ∃ (P : Matrix _ Unit F) (Q : J → Matrix Unit _ F), ∀ j, P * Q j = Z j :=
    ⟨P.submatrix ((), ·) id, fun j => Q.submatrix id (j, ·), fun j => ext fun a b => by rw [Matrix.mul_one] at e; exact congr($e ((), a) (j, b)).trans (mul_one _)⟩
  obtain ⟨P', hP⟩ := exists_quasi_matrix P
  choose H hH using fun j => exists_quasi_matrix (P' * Z j)
  refine ⟨fun j => (P' * Z j * H j) () (), ?_⟩
  filter_upwards [key φ α, pencil_le α φ (Y' := Z) P' H fun _ => rfl, pencil_le α φ (Y := Z) (Y' := fun j => P' * Z j * H j) P (P' * Z ·) fun j => by
    rw [Matrix.mul_assoc P, hH]; simp only [← e, ← Matrix.mul_assoc, hP]] with s k a b f c
  rw [← k f c, ← (a f c).antisymm (b f c), ← mrank_submatrix _ (.prodPUnit α) (.prodPUnit J), pencil]
  exact congrArg (_ * mrank ·) rfl

variable [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) (m : J → S.Mark) {a : S.ι → ℝ} {ε : ℝ}

theorem dim_copy (g : GaussianFoundations.Laurent.Sym) (f : J → α → F) : γ.dim (.range fun j => (m j, (g • f) j)) a = γ.dim (.range fun j => (m j, f j)) a := by
  refine tendsto_nhds_unique (γ.tendsto_dim m _ (fun j p => g • γ.lift (f j p)) (fun j p => ?_) a) ((γ.tendsto_dim m f _ (fun _ _ => γ.mk_lift _) a).congr fun i => ?_)
  · exact (UltraPower.smul_mk ..).symm.trans (congr(g • $(γ.mk_lift _)).trans (map_smul γ.emb.toOpHom ..).symm)
  obtain ⟨q, h⟩ := exists_presents_small (g := fun k => ⌈a k * S.units (γ.n i) k⌉) m (S.units (γ.n i)) (Fintype.card_fin _).ge
  refine congrArg (· / _) (sub_right_injective ((h.sol _).symm.trans (Eq.trans ?_ (h.sol _))))
  rw [← mrank_map _ (MulSemiringAction.toRingHom _ R g)]
  congr 1; ext; simp [Algebra.smul_def, RamanujanBound.smul_algebraMap]

theorem dim_ones : (card α - 1) * γ.dim (∅ : Problem S F Unit) a ≤ γ.dim (.range fun j => (m j, fun _ : α => 1)) a := by
  refine le_of_tendsto_of_tendsto' ((γ.tendsto_dim_lift Set.finite_empty a).const_mul _) (γ.tendsto_dim m _ (fun _ _ => 1) (by simp) a) fun i => ?_
  obtain ⟨q, h⟩ := exists_presents_small (g := fun k => ⌈a k * S.units (γ.n i) k⌉) m (S.units (γ.n i)) (Fintype.card_fin _).ge
  have := (h.sol fun _ (_ : α) => (1 : R)).ge.trans ((mrank_submatrix_le (of fun p (c : J × _) => q c.1 p c.2 • (1 : R)) Prod.snd id).trans (mrank_le_height _))
  rw [Germs.scaled, Problem.size, Problem.map, Set.image_empty, Problem.rdim_sol_empty_eq_card_mul, ← mul_div_assoc, Fintype.card_unit, Nat.cast_one, one_mul, sub_one_mul]
  exact div_le_div_of_nonneg_right (sub_le_comm.1 (this.trans (by simp))) (γ.vol_pos ..).le

variable (α) in
theorem exists_model [γ.HasLine] (pos : ∀ k, S.moving k → 0 < a k) (hε : 0 < ε) : ∃ (Φ : Type) (_ : Fintype Φ) (Y : J → Matrix Φ Φ F), ∃ κ > 0, ∀ᶠ s : Finset F in atTop,
    ∀ f : J → α → UltraPower R γ.filter, (∀ x ∈ s, ∀ j p, x ⫫ f j p) →
      |card α * γ.all.dim (∅ : Problem S _ Unit) a - γ.all.dim (.range fun j => (m j, f j)) a - κ * pencil γ.emb f Y| ≤ 3 * ε := by
  classical
  obtain ⟨E, est⟩ := exists_estimate (m := m) (fun _ _ => good_field) (fun _ _ => over_bar _) pos hε
  obtain ⟨β, β', _, _, A, eq⟩ := E.exists_matrices α
  let used := Sum.inl ∘ Sum.inl ⁻¹' .range fun p : _ × _ × _ => A p.1 p.2.1 p.2.2
  have : Fintype used := ((Set.finite_range _).preimage (Sum.inl_injective.comp Sum.inl_injective).injOn).fintype
  obtain ⟨y, model⟩ := Germs.HasLine.out (γ := γ) β β' (Subtype.val : used → _) E.b_pos (div_pos hε E.κ_pos)
  obtain ⟨y, rfl⟩ := Subtype.val_injective.surjective_comp_right y
  choose e idem term using fun t : Term _ => t.exists_idempotent y
  refine ⟨E.Φ, inferInstance, fun j => (E.p j).map (e E.space * (1 - e (E.mark j)) * algebraMap Qbar F ·), E.κ, E.κ_pos, ?_⟩
  filter_upwards [eventually_all.2 fun k : used => eventually_mem (y k), eventually_all.2 fun j => eventually_mem (e (E.mark j))] with s hy he f ap
  obtain ⟨U, x⟩ := reads_one (m := m) γ.all E.b_pos pos f
  replace x := est x
  have val : E.value (γ.emb <| y ·) (algebraMap Qbar _) f = E.κ * pencil γ.emb f fun j => (E.p j).map (e E.space * (1 - e (E.mark j)) * algebraMap Qbar F ·) := by
    refine congrArg (E.κ * ·) ?_
    convert codim_eq (γ.emb (e E.space)) (p := fun j : J × E.Φ => 1 - γ.emb (e (E.mark j.1))) (f := fun j (a : α × E.Φ) => algebraMap Qbar _ (E.p j.1 a.2 j.2) * f j.1 a.1)
      fun j a => .mul_right (Algebra.commutes ..).symm (.sub_left (.one_left _) (γ.emb.apart_iff.2 (ap _ (he _) ..)).commute) using 2
    · refine Submodule.ext fun v => (term _ (γ.emb : F →+* _) v).trans (Iff.trans ⟨(⟨v, ·⟩), ?_⟩ Submodule.mem_span_singleton.symm)
      rintro ⟨v, rfl⟩; simp [mul_assoc, ← map_mul, idem]
    · ext j v; exact (term (E.mark j.1) (γ.emb : F →+* _) v).trans (c := v * (1 - γ.emb (e (E.mark j.1))) = 0) (by rw [mul_sub, sub_eq_zero, mul_one, eq_comm]; rfl)
    · simp [pencil, mul_assoc, AlgHomClass.commutes]
  let c (s : (J × E.Φ) × α × E.Φ) := algebraMap Qbar _ (E.p s.1.1 s.2.2 s.1.2) * f s.1.1 s.2.1
  have near (t) : |mrank (subst (Sum.elim U.x (U.φ <| c ·)) (A t)) - mrank (subst (Sum.elim (γ.emb <| y ·) c) (A t))| ≤ ε / E.κ := by
    have (p : β) (q : β') : ∃ z : used ⊕ UltraPower R γ.filter, (∀ x (k : used), z = .inr x → y k ⫫ x) ∧ z.map (↑) id = (A t p q).elim (Sum.map id c) fun n : ℤ => .inr (Int.cast n) := by
      rcases h : A t p q with (s | s) | n
      · exact ⟨.inl ⟨s, (t, p, q), h⟩, by simp⟩
      · exact ⟨.inr _, by rintro _ k ⟨⟩; exact ((Apart.of_fixed (RamanujanBound.smul_algebraMap · _)).mul (ap _ (hy k) ..).symm).symm, rfl⟩
      · exact ⟨.inr (n : UltraPower R γ.filter), by rintro _ k ⟨⟩; exact (Apart.of_fixed fun g => map_intCast (MulSemiringAction.toRingHom _ (UltraPower R γ.filter) g) n).symm, rfl⟩
    choose B off same using this
    convert model (of B) fun p q x k => off p q x k using 3
    · rw [← (U.lineRank _).trans (congrArg (γ.all.lineRank · _) (one_mul _))]
      refine congrArg _ (ext fun p q => ?_)
      simp only [subst, map_apply, of_apply, same]; rcases A t p q with (_ | _) | _ <;> simp
    · refine congrArg _ (ext fun p q => Eq.trans ?_ (congr(($(same p q)).elim (γ.emb <| y ·) id).symm.trans (Sum.elim_map ..)))
      simp only [subst, map_apply]; rcases A t p q with (_ | _) | _ <;> rfl
  rw [← val, eq]; rw [eq] at x
  replace near (t) := abs_le.1 ((abs_mul ..).trans_le ((le_div_iff₀' (abs_pos.2 E.κ_pos.ne')).1 ((abs_of_pos E.κ_pos).symm ▸ near t)))
  simp [abs_le, c] at x near ⊢
  constructor <;> linarith

instance [γ.HasLine] : γ.HasModels := ⟨fun {S J _} α _ m a ε pos hε => by
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (3 + 4 * card α)
  obtain ⟨Φ, _, Y, κ, hκ, model⟩ := exists_model α γ m (fun k _ => pos k) hδ
  have same : γ.dim (∅ : Problem S F Unit) a = γ.all.dim (∅ : Problem S _ Unit) a := tendsto_nhds_unique (γ.tendsto_dim_lift Set.finite_empty a)
    (by simpa only [Problem.map, Set.image_empty] using γ.all.tendsto_dim_lift (α := Unit) Set.finite_empty a)
  rw [same]
  have hv : 0 ≤ γ.all.dim (∅ : Problem S _ Unit) a := γ.all.dim_nonneg
  obtain _ | ⟨⟨a₀⟩⟩ := isEmpty_or_nonempty α
  · refine ⟨0, fun f _ => ?_⟩
    have := model.exists.elim fun _ h => h f (by simp)
    simp [pencil, Subsingleton.elim (of _) 0] at this small ⊢; linarith
  have bound : κ * pencil (.id F) (fun _ (_ : Unit) => 1) Y ≤ γ.all.dim (∅ : Problem S _ Unit) a + 3 * δ := by
    have x := abs_le.1 (model.exists.elim fun _ h => h (fun _ _ => 1) fun _ _ _ _ => Apart.one.symm)
    have y : pencil (.id F) (fun _ (_ : Unit) => 1) Y ≤ pencil (γ.emb : F →+* UltraPower R γ.filter) (fun _ (_ : α) => 1) Y := by
      rw [pencil, ← mrank_map _ γ.emb]; exact le_trans (congrArg mrank (by ext; simp)).le (mrank_submatrix_le _ (a₀, ·.2) id)
    grw [y]; linarith [dim_ones (α := α) (a := a) γ.all m]
  obtain ⟨p, q, hp, lo, hi⟩ : ∃ p q : ℕ, (0 : ℝ) < p ∧ p * (γ.all.dim (∅ : Problem S _ Unit) a + 3 * δ) < q * κ ∧ q * κ ≤ p * (γ.all.dim (∅ : Problem S _ Unit) a + 4 * δ) := by
    obtain ⟨p, h⟩ := exists_nat_gt (κ / δ)
    refine ⟨p, _, h.trans' (by positivity), (div_lt_iff₀ hκ).1 (Nat.lt_succ_floor _), ?_⟩
    grw [Nat.cast_succ, Nat.floor_le (by positivity), add_mul, div_mul_cancel₀ _ hκ.ne']; linarith [(div_lt_iff₀ hδ).1 h]
  have : NeZero q := ⟨by rintro rfl; exact lo.not_ge (by rw [Nat.cast_zero, zero_mul]; positivity)⟩
  obtain ⟨y, scale⟩ := exists_scale α (γ.emb : F →+* UltraPower R γ.filter) Y (p := p) (q := q) (le_of_mul_le_mul_left (by nlinarith) hκ)
  obtain ⟨s, model, scale⟩ := (model.and scale).exists
  refine ⟨y, fun f ap => ?_⟩
  obtain ⟨g, fix, ap⟩ := (pi_apart.2 fun j => (pi_apart.2 fun j' => pi_apart.2 fun p => (ap j j' p).symm).symm).exists_copy (Subtype.val : s → F)
  replace ap (x m j p) : x ⫫ (g⁻¹ • f) j p := ((((inv_smul_smul g (Subtype.val : s → F) ▸ ap.smul g⁻¹).apply ⟨x, m⟩).symm.apply j).apply p).symm
  replace model := abs_le.1 (model _ ap)
  replace scale := scale (g⁻¹ • f) fun x m j p => (γ.emb.apart_iff.2 (ap x m j p)).commute
  rw [dim_copy] at model
  rw [← mrank_map _ (MulSemiringAction.toRingHom _ (UltraPower R γ.filter) g), show Matrix.map _ _ = of fun p j => γ.emb (y j) * f j p from ext fun p j => by
    simp [show g • γ.emb (y j) = γ.emb (y j) from (map_smul γ.emb.toOpHom ..).symm.trans congr(γ.emb ($fix j))]] at scale
  have x := mrank_nonneg (of fun p j => γ.emb (y j) * f j p)
  have z := mrank_le_height (of fun p j => γ.emb (y j) * f j p)
  generalize mrank (of fun p j => γ.emb (y j) * f j p) = r, pencil _ (g⁻¹ • f) Y = r', γ.all.dim (∅ : Problem S _ Unit) a = v at *
  replace lo : (v + 3 * δ) * r ≤ κ * r' := le_of_mul_le_mul_left (by nlinarith only [lo, scale, x, hκ]) hp
  replace hi : κ * r' ≤ (v + 4 * δ) * r := le_of_mul_le_mul_left (by nlinarith only [hi, scale, x, hκ]) hp
  exact abs_le.2 ⟨by nlinarith only [hi, model.2, z, hδ, small], by nlinarith only [lo, model.1, x, z, hδ, small]⟩⟩

end GaussianVarieties.Transfer
