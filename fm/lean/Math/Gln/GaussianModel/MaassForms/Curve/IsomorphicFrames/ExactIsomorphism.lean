import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames.IsomorphismsWithAuxiliarySubspacesWitness
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass.Copying

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] {ι κ μ J : Type} [Finite ι] [Finite κ] [Finite μ] {F : SubField Ω} {Q Q' : Ω.Sub Unit} {X X' : J → Ω.Sub Unit}
  {δ e e' : ℝ} {S : Set Site}

def Sends (F : SubField Ω) (e : ℝ) (Y : J → Ω.Sub ι) (Y' : J → Ω.Sub κ) : Prop := ∃ Δ, F Δ ∧ ∀ j, dist (relImage Δ (Y j)) (Y' j) ≤ e

namespace Sends

variable {Y Z : J → Ω.Sub ι} {Y' : J → Ω.Sub κ} {Y'' : J → Ω.Sub μ}

theorem of_dist (h : ∀ j, dist (Y j) (Z j) ≤ e) : Sends F e Y Z := ⟨relOfMat 1, by simp, by simpa⟩

theorem mono (h : Sends F e Y Y') (l : e ≤ e') : Sends F e' Y Y' := h.imp fun _ h => ⟨h.1, fun j => (h.2 j).trans l⟩

theorem trans : Sends F e Y Y' → Sends F e' Y' Y'' → Sends F (e + e') Y Y'' := fun ⟨Δ, m, h⟩ ⟨Γ, m', h'⟩ =>
  ⟨Γ.relComp Δ, F.toClass.relComp m' m, fun j => by grw [relImage_relComp, dist_triangle _ (Γ.relImage (Y' j)), h', dist_relImage, h]; simp⟩

theorem prod : Sends F e Y Y' → Sends F (e + e) (fun j => (Y j).prod (Y j)) fun j => (Y' j).prod (Y' j) := fun ⟨Δ, m, h⟩ =>
  ⟨Δ.relProd Δ, F.toClass.relProd m m, fun j => by simpa using add_le_add (h j) (h j)⟩

theorem of_congruent {D M : Ω.Sub ι} (d : F D) (m : F M) (l : ∀ j, Z j ≤ M) (h : ∀ j, dist (Y j ⊔ D) (Z j ⊔ D) ≤ e) : Sends F (e + rk (D ⊓ M)) Y Z := by
  refine ⟨D.comap (.snd - .fst) ⊓ M.comap .snd, by in_class, fun j => ?_⟩
  have k : (D.comap (.snd - .fst) ⊓ M.comap .snd).relImage (Y j) = (Y j ⊔ D) ⊓ M := Lin.Sub.ext fun v => by
    have this (u) : (D.comap (.snd - .fst)).Rel u v ↔ ∃ w ∈ D, u + w = v := by simp [Lin.Sub.Rel, ← eq_sub_iff_add_eq']
    simp only [mem_relImage, rel_inf, rel_comap_snd, this, ← and_assoc, exists_and_right, Lin.Sub.mem_inf, Lin.Sub.mem_sup]
  grw [k, dist_triangle _ ((Z j ⊔ D) ⊓ M), dist_inf_inf, h j, sup_inf_assoc_of_le _ (l j), dist_self, dist_comm, dist_of_le le_sup_left, rk_sup_le]
  linarith

theorem perm [Finite J] (r : F.Rich) (o : ∀ j, old F (X j)) (g) (p : 0 < e) : Sends F e X fun j => perm g (X j) := by
  obtain ⟨Θ, m, -, -, h⟩ := r.exists_swap_family o g Set.countable_empty (by simp) p
  refine ⟨Θ, m, fun j => le_of_eq_of_le (congrArg (dist · _) ?_) (h j).le⟩
  ext y; rw [mem_relImage, mem_turn]; exact exists_congr fun x => and_congr_right' ⟨fun h _ => h, fun h => h ()⟩

end Sends

variable [Complete Ω] (r : F.Rich)
include r

theorem exists_iso {Δ : Ω.Sub (ι ⊕ κ)} {M : Ω.Sub ι} {M' : Ω.Sub κ} (d : F Δ) (m : F M) (m' : F M') (e : rk M' = rk M) :
    ∃ Θ, F Θ ∧ GraphIso Θ ⊥ M ⊥ M' ∧ ∀ Y ≤ M, dist (Θ.relImage Y) (Δ.relImage Y) ≤ 2 * exc M' (Δ.relImage M) + 3 * rk (Δ.relImage ⊥) := by
  let K (b : Bool) : Ω.Sub (ι ⊕ κ) := cond b (ker .fst) (ker .snd)
  have k (b) : old F (K b) := le_baseConstantPart (by cases b <;> exact F.comap F.bot)
  have x {μ : Type} [Finite μ] (f : Mat (ι ⊕ κ) μ) (C : Ω.Sub _) : exc C (ker f) = rk (C.map f) := by linarith [excess_eq_rank_sub_rank_inf₂ C (ker f), rk_exact f C]
  have p₁ : (M.prod M').map .fst = M := by ext; rw [mem_map_fst]; simpa using fun _ => ⟨0, zero_mem _⟩
  have p₂ : (M.prod M').map .snd = M' := by ext; rw [mem_map_snd]; simpa using fun _ => ⟨0, zero_mem _⟩
  have full (b) : exc (M.prod M') (K b) = rk M := by cases b <;> simp only [K, cond, x, p₁, p₂, e]
  set Γ := Δ ⊓ M.prod M'
  have big (b) : rk M - exc M' (Δ.relImage M) - rk (Δ.relImage ⊥) ≤ exc Γ (K b) := by
    have a : Γ.map .snd = M' ⊓ Δ.relImage M := by ext; simp only [Γ, mem_map_snd, rel_inf, rel_prod, Lin.Sub.mem_inf, mem_relImage]; grind
    have s : rk (Γ.comap .inr) ≤ rk (Δ.relImage ⊥) := relImage_bot Δ ▸ rk_mono (comap_mono _ inf_le_left)
    have := excess_eq_rank_sub_rank_inf₂ M' (Δ.relImage M); rw [← a] at this
    cases b <;> simp only [K, cond, x] <;> linarith [rk_map_fst_add Γ, rk_map_snd_add Γ, rk_nonneg (Γ.comap .inl), rk_nonneg (Δ.relImage ⊥)]
  set t := min (exc Γ (K true)) (exc Γ (K false))
  have tl (b) : t ≤ exc Γ (K b) := by cases b <;> simp [t]
  obtain ⟨C, c, l, rC, z⟩ := r.exists_general k (F.inf d (F.prod m m')) (t := t) (by simp [t]) ((tl true).trans (excess_le_rk₂ ..))
  obtain ⟨Θ, θ, lo, hi, rΘ, g⟩ := r.exists_general_between k c (F.prod m m') (l.trans inf_le_right) (t := rk M)
    (by grw [rC, tl true, ← full true]; exact excess_mono₃ inf_le_right le_rfl) (by simp)
  have one (b) : rk M ≤ exc Θ (K b) := by
    obtain g | g := g b
    · have := z b; rw [min_eq_left (tl b), excess_eq_rank_sub_rank_inf₂] at this
      linarith [excess_eq_rank_sub_rank_inf₂ Θ (K b), rk_mono (le_inf ((inf_comm ..).le.trans g) inf_le_right : Θ ⊓ K b ≤ C ⊓ K b)]
    · grw [← full b, g, excess_sup_le₂]; simp
  have a := one true; have b := one false; simp only [K, cond, x] at a b
  have i : GraphIso Θ ⊥ M ⊥ M' := ⟨eq_of_le_of_rk_le ((Lin.Sub.map_mono _ hi).trans p₁.le) a, rk_eq_zero.1 (le_antisymm (by linarith [rk_map_snd_add Θ]) (rk_nonneg _)),
    eq_of_le_of_rk_le ((Lin.Sub.map_mono _ hi).trans p₂.le) (e ▸ b), rk_eq_zero.1 (le_antisymm (by linarith [rk_map_fst_add Θ]) (rk_nonneg _))⟩
  refine ⟨Θ, θ, i, fun Y y => ?_⟩
  have u := i.rk_relImage Y; rw [inf_eq_left.2 y, excess_bot₂, rk_bot] at u
  have v := rk_relImage Δ Y; rw [← relImage_bot] at v
  have : _ ≤ t := le_min (big true) (big false)
  linarith [dist_eq_two_mul_excess (Θ.relImage Y) (Δ.relImage Y), exc_relImage_le₂ Θ Δ Y Y, excess_self₃ Y, excess_mono₃ (le_refl Θ) (l.trans inf_le_left), excess_of_ge₂ lo,
    rk_mono (inf_le_left : Y ⊓ Δ.map .fst ≤ Y), rk_nonneg (Y ⊓ Δ.comap .inl)]

theorem exists_shrink [Finite J] (o : ∀ j, old F (X j)) (q : F Q) (i : ∀ j, Indep (X j) Q) {t} (l : ∀ j, X j ≤ X t) {m : ℝ} (p : 0 < m)
    (lm : m ≤ rk (X t ⊓ Q)) (le : rk (X t ⊓ Q) - m < e) (c : S.Countable) : ∃ Q', F Q' ∧ On Sᶜ Q' ∧ rk (X t ⊓ Q') = m ∧
      Sends F e (X · ⊓ Q) (X · ⊓ Q') ∧ Sends F e (X · ⊓ Q') (X · ⊓ Q) := by
  obtain ⟨A', x, y⟩ := Indep.exists_common (β := Unit) fun j _ => i j
  obtain ⟨A, s, a, x⟩ := On.exists_countable_family x
  obtain ⟨B, s', b, y⟩ := On.exists_countable (y ())
  have pos := p.trans_le lm
  obtain ⟨Z, z, oz, rz⟩ := r.ample.exists_rk (a.union b) (div_pos p pos).le ((div_le_one pos).2 lm)
  obtain ⟨B', s'', b', y'⟩ := On.exists_countable (S := Aᶜ) (X := Q ⊓ Z) (by sites)
  obtain ⟨g, f, d⟩ := exists_copy a b' c (by sites)
  have k (j) : perm g (X j ⊓ Q ⊓ Z) = X j ⊓ perm g (Q ⊓ Z) := by simp [On.fixed (x j) f, inf_assoc]
  have n (j) : rk (X j ⊓ Q ⊓ Z) = rk (X j ⊓ Q) * rk Z := Indep.rk_inf (by sites [x j])
  have nt : rk (X t ⊓ Q) * rk Z = m := by rw [rz]; field_simp
  have near (j) : dist (X j ⊓ Q ⊓ Z) (X j ⊓ Q) ≤ rk (X t ⊓ Q) - m := by
    rw [dist_of_le inf_le_left, n]; nlinarith [rk_le_one Z, rk_mono (inf_le_inf_right Q (l j))]
  have w (j) : old F (X j ⊓ Q ⊓ Z) := (old F).inf ((old F).inf (o j) (le_baseConstantPart q)) (le_baseConstantPart z)
  refine ⟨perm g (Q ⊓ Z), F.perm_mem g (F.inf q z), On.compl (On.image y' g) d, by rw [← k, Emb.rk_eq, n, nt], ?_, ?_⟩
  · simpa only [k, add_sub_cancel] using (Sends.of_dist fun j => (dist_comm ..).trans_le (near j)).trans (.perm r w g (sub_pos.2 le))
  · have := Sends.perm r (fun j => (old F).perm_mem g (w j)) g⁻¹ (sub_pos.2 le)
    simp only [perm_inv_perm] at this
    simpa only [k, sub_add_cancel] using this.trans (.of_dist near)

theorem Sends.witness [Finite J] {b t : J} (h : Sends F (δ * rk (X t ⊓ Q)) (X · ⊓ Q) (X' · ⊓ Q')) (m : F (X t) ∧ F (X' t) ∧ F Q ∧ F Q')
    (x : ∀ j, X j ≤ X t ∧ Indep (X j) Q ∧ old F (X j)) (x' : ∀ j, X' j ≤ X' t ∧ Indep (X' j) Q' ∧ old F (X' j)) (z : X b = ⊥ ∧ X' b = ⊥)
    (n : X t ⊓ Q ≠ ⊥) (n' : X' t ⊓ Q' ≠ ⊥) (p : 0 < δ) (a : |rk (X t ⊓ Q) - rk (X' t ⊓ Q')| ≤ δ * rk (X t ⊓ Q)) (c : S.Countable) :
    ∃ Q Q' Θ, On Sᶜ Q ∧ On Sᶜ Q' ∧ Witness F (100 * δ) (X t) X (X' t) X' Q Q' Θ := by
  rw [← rk_pos] at n n'; rw [abs_le] at a
  have pos := lt_min n n'; have := mul_pos p n
  have lo : rk (X t ⊓ Q) - δ * rk (X t ⊓ Q) ≤ min (rk (X t ⊓ Q)) (rk (X' t ⊓ Q')) := le_min (by linarith) (by linarith)
  have lo' : rk (X' t ⊓ Q') - δ * rk (X t ⊓ Q) ≤ min (rk (X t ⊓ Q)) (rk (X' t ⊓ Q')) := le_min (by linarith) (by linarith)
  obtain ⟨R, f, o, k, -, s⟩ := exists_shrink (e := 2 * (δ * rk (X t ⊓ Q))) r (fun j => (x j).2.2) m.2.2.1 (fun j => (x j).2.1) (fun j => (x j).1) pos
    (min_le_left ..) (by linarith) c
  obtain ⟨R', f', o', k', s', -⟩ := exists_shrink (e := 2 * (δ * rk (X t ⊓ Q))) r (fun j => (x' j).2.2) m.2.2.2 (fun j => (x' j).2.1) (fun j => (x' j).1) pos
    (min_le_right ..) (by linarith) c
  obtain ⟨Δ, d, near⟩ := (s.trans h).trans s'
  obtain ⟨Θ, θ, i, g⟩ := exists_iso r d (F.inf m.1 f) (F.inf m.2.1 f') (k'.trans k.symm)
  refine ⟨R, R', Θ, o, o', ⟨f, f', θ⟩, ⟨by rintro rfl; simp [← k] at pos, by rintro rfl; simp [← k'] at pos⟩, i, fun j => ?_⟩
  rw [← k] at lo pos k'
  obtain small | large := le_total δ (1 / 2)
  · have u := near b; simp only [z, bot_inf_eq, dist_bot] at u
    have : rk (X t ⊓ Q) ≤ 2 * rk (X t ⊓ R) := by nlinarith
    have v := near t; rw [dist_comm] at v
    nlinarith [dist_triangle (Θ.relImage (X j ⊓ R)) (Δ.relImage (X j ⊓ R)) (X' j ⊓ R'), g _ (inf_le_inf_right R (x j).1), near j,
      excess_le_dist₂ (X' t ⊓ R') (Δ.relImage (X t ⊓ R))]
  · grw [dist_triangle _ ⊥, dist_bot, bot_dist, i.relImage_le, (x' j).1]; nlinarith

theorem exists_double (c : S.Countable) (x : ∀ j, On S (X j)) (q : F Q) (o : On Sᶜ Q) (l : rk Q ≤ 1 / 2) : ∃ R, F R ∧ On Sᶜ R ∧ rk R = 2 * rk Q ∧
    Sends F 0 (X · ⊓ R) (fun j => (X j ⊓ Q).prod (X j ⊓ Q)) ∧ Sends F 0 (fun j => (X j ⊓ Q).prod (X j ⊓ Q)) (X · ⊓ R) := by
  obtain ⟨R, f, o', k⟩ := r.ample.exists_rk (t := 2 * rk Q) c (by simp) (by linarith)
  obtain ⟨Ψ, m, i⟩ := r.exists_graphIso F.bot f F.bot (F.prod q q) bot_le bot_le (by simp [k, two_mul])
  obtain ⟨g, e, off⟩ := exists_perm_off_family (β := Unit) (X := fun b : Bool => cond b Q R) c (by simp [o, o']) fun _ => Ψ
  have e := Bool.forall_bool.1 e
  have i : GraphIso (perm g Ψ) ⊥ R ⊥ (Q.prod Q) := by simp only [cond] at e; simpa [e] using i.hom (perm g).toHom
  have d (j) : Indep (perm g Ψ) (X j) := (On.indep_compl (x j) (off ())).symm
  have p (j) : (X j ⊓ Q).prod (X j ⊓ Q) = Q.prod Q ⊓ (X j).pow _ := by
    ext y; simp only [Lin.Sub.mem_prod, Lin.Sub.mem_inf, mem_pow, Sum.forall]
    exact ⟨fun h => ⟨⟨h.1.2, h.2.2⟩, fun _ => h.1.1, fun _ => h.2.1⟩, fun h => ⟨⟨h.2.1 (), h.1.1⟩, h.2.2 (), h.1.2⟩⟩
  refine ⟨R, f, o', k, ⟨_, F.perm_mem g m, fun j => ?_⟩, _, F.toClass.relSymm (F.perm_mem g m), fun j => ?_⟩ <;> simp only [p, inf_comm (X j) R]
  · simpa [i.relImage_source] using iso_inf_pow i (d j) R
  · rw [iso_inf_pow i.symm ((Apart _).relSymm (d j)), i.symm.relImage_source, pow_unit, dist_self]

theorem Sends.large (h : Sends F (δ * rk Q) (X · ⊓ Q) (X' · ⊓ Q')) (c : S.Countable) (x : ∀ j, On S (X j)) (x' : ∀ j, On S (X' j))
    (q : F Q ∧ On Sᶜ Q) (q' : F Q' ∧ On Sᶜ Q') (n : Q ≠ ⊥) {u u' : ℝ} (e : u * rk Q = u' * rk Q') :
    ∃ R R', (F R ∧ On Sᶜ R) ∧ (F R' ∧ On Sᶜ R') ∧ u * rk R = u' * rk R' ∧ 1 / 2 ≤ rk R + rk R' ∧ Sends F (δ * rk R) (X · ⊓ R) (X' · ⊓ R') := by
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt (1 / rk Q) one_lt_two
  rw [div_lt_iff₀ (rk_pos.2 n)] at l; clear n
  induction k generalizing Q Q' with
  | zero => linarith [rk_le_one Q]
  | succ k ih =>
    obtain large | small := le_total (1 / 2) (rk Q + rk Q')
    · exact ⟨Q, Q', q, q', e, large, h⟩
    obtain ⟨R, f, o, a, s, -⟩ := exists_double r c x q.1 q.2 (by linarith [rk_nonneg Q'])
    obtain ⟨R', f', o', a', -, s'⟩ := exists_double r c x' q'.1 q'.2 (by linarith [rk_nonneg Q])
    exact ih (((s.trans h.prod).trans s').mono (by rw [a]; linarith)) ⟨f, o⟩ ⟨f', o'⟩ (by rw [a, a']; linarith) (by rw [a]; rw [pow_succ] at l; linarith)

theorem exists_sends_down {E : Ω.Sub Unit} (c : Cancel S ⊥ E) (m : c.In F.toClass) (s : S.Countable) {A : Set Site} (a : A.Countable) :
    ∃ R Δ, F Δ ∧ On Aᶜ R ∧ rk R = rk c.Q * rk E ∧ ∀ Y, On A Y → relImage Δ (Y ⊓ c.Q) = c.down Y ⊓ R := by
  have k := c.scale
  have : NeZero c.n := ⟨fun e => by simp [e] at k⟩
  obtain ⟨Φ, p, f, o⟩ := r.ample.exists_packing (Fin c.n) (a.union (s.union c.countable))
  have b := (On _).packBase o
  have d (Y : Ω.Sub Unit) : c.ψ.graph.relPreimage (Y.pow _) = c.down Y := by ext y; simp [c.mem_down]
  have u (Y) : Φ.relPreimage Y = unpack Φ (⊤ ⊓ Y.pow Unit) := by simp [relPreimage, unpack, inf_comm]
  have q : c.down c.Q = ⊤ := top_unique fun y _ => by
    have : c.ψ y ∈ (E ⊓ c.Q).pow _ := by simpa only [bot_sup_eq] using (le_sup_left.trans c.range.le) (by simp)
    rw [← d]; simpa using fun i => (mem_pow.1 this i).2
  refine ⟨packBase Φ, c.ψ.graph.relSymm.relComp Φ.relSymm, F.toClass.relComp (F.toClass.relSymm m.1) (F.toClass.relSymm f), by sites, ?_, fun Y y => ?_⟩
  · rw [p.rk_base]; exact inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using k)
  rw [relImage_relComp, relImage_relSymm, relImage_relSymm, u, p.packs.unpack_inf_pow (by sites [c.on_Q]), p.packs.unpack_top,
    show (packBase Φ).pow (Fin c.n) ⊓ (Y ⊓ c.Q).pow _ = (packBase Φ ⊓ (Y ⊓ c.Q)).pow _ by ext; simp [forall_and], d, c.down_inf (by simp),
    c.down_inf (by simp), q, c.down_off (Y := packBase Φ) (by sites), inf_top_eq, inf_comm]

end Maass.Copying
