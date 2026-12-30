import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.RowRanks

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Model.Over NearSectionPair
open Grand.Limit (Divisors)
open Products.Lat (Divides unit)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b f o : Deg H} {B : Ground} {A : B.Tame tripleUltrafilter}
  (c : B.Cell tripleUltrafilter) (m : ℕ) {φ : X.E n₀} {x : Up F}

local notation "𝐡" => Tests.Space.polar H

theorem exists_value (s : B.SplitsAt tripleUltrafilter) (U) (h : ∀ e, (∀ y x : s.ring, y.1 * U = x → s.loc c m y * e = 0) → e = 0) :
    ∃ u, ∀ y x : s.ring, y.1 * U = x → s.loc c m y * u = s.loc c m x := by
  obtain ⟨Z, null, rank⟩ := (s.specialises c m).exists_split (!![1; (0 : UltraPower B.E tripleUltrafilter)] * !![U, -1])
  replace null (j) : U * B.generic _ (Z 0 j) = B.generic _ (Z 1 j) := by simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, add_neg_eq_zero] using congrFun₂ null 0 j
  obtain ⟨q, eq⟩ : ∃ q : Fin 2 → Matrix Unit (Fin 2) (Op (c.Λ m).L), ∀ i u j, q i u j = c.ρ m (Z i j) := ⟨_, fun _ _ _ => rfl⟩
  have rel {y x : s.ring} (e : y.1 * U = x) : s.loc c m y • q 1 = s.loc c m x • q 0 := Matrix.ext fun _ j => by
    let z (i) : s.ring := ⟨B.generic _ (Z i j), s.mem_ring.2 (s.isLocal _)⟩
    have val (i) : c.ρ m (Z i j) = s.loc c m (z i) := (s.loc_mk _).symm
    simp only [Matrix.smul_apply, eq, val, smul_eq_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (show y.1 * B.generic _ _ = x.1 * B.generic _ _ by rw [← null, ← e, mul_assoc]))
  obtain ⟨w, reg, -⟩ := Mx.regular (q 0)
  have graph : q 1 * w * q 0 = q 1 := sub_eq_zero.1 <| Matrix.ext fun i j => h _ fun y x e => congrFun₂ (show s.loc c m y • (q 1 * w * q 0 - q 1) = 0 by
    rw [smul_sub, ← Matrix.smul_mul, ← Matrix.smul_mul, rel e, Matrix.smul_mul, Matrix.smul_mul, reg, sub_self]) i j
  rw [show Z.map (c.ρ m) = (Matrix.of fun i (_ : Unit) => ![1, (q 1 * w) () ()] i) * q 0 from Matrix.ext <| Fin.forall_fin_two.2
    ⟨by simp [Matrix.mul_apply, eq], fun j => (eq 1 () j).symm.trans (congrFun₂ graph () j).symm⟩] at rank
  grw [Mx.rk_mul_le_right, Mx.rk_mul_le_right, Mx.rk_le_rows !![U, -1]] at rank
  have k := Mx.rk_sylvester (1 - q 0 * w) (q 0)
  rw [Matrix.sub_mul, reg, Matrix.one_mul, sub_self, Mx.rk_zero] at k
  have onto : 1 = q 0 * w := sub_eq_zero.1 (eq_zero_of_rk fun _ _ => by simp at k rank; linarith)
  exact ⟨(q 1 * w) () (), fun y x e => by
    simpa using congrFun₂ (show s.loc c m y • (q 1 * w) = s.loc c m x • 1 by rw [onto, ← Matrix.smul_mul, rel e, Matrix.smul_mul]) () ()⟩

variable [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A} {n : Deg H → ℕ}
  (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))

variable (T) in
structure NearSectionPair.IsMonomial (φ : X.E n₀) (x : Up F) : Prop where
  isUnit : IsUnit x
  mirrored : S.IsMirrored (QuaternionForms.move T.free x)
  mem : up T.ι x ∈ Y.wideSec (X.val n₀ · φ)

omit [Serves Y.C F] in
theorem NearSectionPair.IsMonomial.exists_ratio (h : T.IsMonomial φ x) (big : X.IsBig H) {θ : ℝ} (p : 0 < θ) : ∃ σ β : I → Y.Ring, ((∀ q, σ q ∈ Y.all.sec ↑(θ • 𝐡)) ∧ IsUnit (Y.seq σ)) ∧
    ((∀ q, β q ∈ Y.all.sec ↑(θ • 𝐡)) ∧ IsUnit (Y.seq β)) ∧ Y.seq (β * 1) * up T.ι x = Y.seq (σ * fun _ => (unit Y φ).1) := by
  obtain ⟨y, same⟩ : ∃ y : Y.flat.Fn, up T.ι x = y := ⟨_, rfl⟩
  have one (φ : X.E n₀) : Y.steady (unit Y (-φ)) * Y.steady (unit Y φ) = 1 := by rw [← map_mul, ← Subring.coe_mul, ← Products.Lat.unit_add]; simp
  obtain ⟨β, mem, u, k⟩ := exists_common (a := 0) big (Divisors.unit_mem (zero_mem _)) (x := fun _ : Fin 1 => y * Y.steady (unit Y (-φ)))
    (fun _ => wideSec_mono (add_neg_cancel _).le (Y.wide.mul (same ▸ h.mem) (steady_mem (Products.Lat.unit_mem Y fun _ => (map_neg ..).le)))) p
  obtain ⟨σ, sec, e⟩ := k 0
  refine ⟨σ, β, ⟨by rwa [add_zero] at sec, e ▸ u.mul (.mul (same ▸ h.isUnit.map _) (isUnit_iff_exists.2 ⟨_, one φ, by simpa using one (-φ)⟩))⟩, ⟨mem, u⟩, ?_⟩
  rw [mul_one, RingHom.map_mul, ← e, ← steady_apply, mul_assoc, mul_assoc, one, mul_one, same]

namespace Sites

def HasValue (x : Up F) (u : Op (c.Λ m).L) : Prop := ∀ ⦃a b s t⦄, Grand.Limit.IsConvex (b - a).1 → Joins a b s → Joins a b t → Y.seq s * up T.ι x = Y.seq t →
  (inner R).on c m a b s * Matrix.diagonal (fun _ : Fin ((inner R).n a) => u) = (inner R).on c m a b t

theorem exists_hasValue (h : T.IsMonomial φ x) (big : X.IsBig H) (thick : (inner R).IsThick) (j : Joins a b (1 : I → Y.Ring)) (k : Joins a b fun _ : I => (unit Y φ).1)
    (conv : Grand.Limit.IsConvex (b - a).1) (pos : size c m R a a ≠ 0) (inj : size c m R a a ≤ size c m R a b) : ∃ u, HasValue c m R x u := by
  let z {a b s} (j : Joins a b s) (i l) : N.splits.ring := ⟨_, N.splits.mem_ring.2 ((inner R).isLocal j i l)⟩
  refine (exists_value c m N.splits (N.Φ (QuaternionForms.move T.free x)) fun e kill => ?_).imp fun u val a b s t c p q e =>
    Matrix.ext fun i l => (Matrix.mul_diagonal ..).trans (val (z p i l) (z q i l) (congrFun₂ (act_mirrored R c p q h.mirrored e) i l))
  let κ : Up Y.C →+* N.splits.ring := (N.Φ.comp (emb _ (Up F)).toRingHom).codRestrict _ fun w => N.splits.mem_ring.2 (N.isLocal (N.order.const w))
  have zero {w} (o : Lies T.reserved w) : (inner R).on c m a a 1 * Matrix.diagonal (fun _ => N.splits.loc c m (κ w) * e) = 0 := eq_zero_of_rk fun ε p => by
    obtain ⟨θ, q, near⟩ := (eventually_mem_nhdsWithin.and (eventually_thick c m R thick j.2 p)).exists
    obtain ⟨σ, β, s, t, eq⟩ := h.exists_ratio big q
    obtain ⟨⟨s, -⟩, t, large, -⟩ := And.intro (near s.1 s.2) (near t.1 t.2)
    replace eq := act_mirrored R (by rw [add_sub_right_comm]; exact conv.add ((convex P).Convex.smul_mem (le_of_lt q) H.2)) (t.mul j) (s.mul k) h.mirrored eq
    have one := rk_frobenius ((inner R).on c m b (b + θ • 𝐡) β) ((inner R).on c m b b 1) ((inner R).on c m a b 1)
    have two := rk_frobenius ((inner R).on c m a (b + θ • 𝐡) (β * 1)) ((inner R).on c m a a 1) (Matrix.diagonal fun _ => N.splits.loc c m (κ w) * e)
    rw [Inner.on_mul _ N.splits c m (.one j.2) t, Inner.on_mul _ N.splits c m j (.one j.2), mul_one, mul_one, Inner.on_mul _ N.splits c m j t] at one
    rw [Inner.on_mul _ N.splits c m (.one j.1) (t.mul j), mul_one (β * 1)] at two
    replace two := two.trans <| add_le_of_nonpos_right <| Eq.le <| Mx.rk_eq_zero.2 <|
      Matrix.ext fun i l => (Matrix.mul_diagonal ..).trans <| .trans (by rw [map_mul, mul_assoc]; rfl) <| kill (z (t.mul j) i l * κ w) (z (s.mul k) i l * κ w) <|
        (((Apart.commute ⟨_, (emb _ (Up F)).lies_iff.2 o, lies_off T.off_free x⟩).map N.Φ).right_comm _).trans (congrArg (· * _) (congrFun₂ eq i l))
    unfold size at inj large; exact le_of_add_le_add_left (two.trans (by linarith))
  obtain ⟨i, l, ne⟩ : ∃ i l, (inner R).on c m a a 1 i l ≠ 0 := by by_contra! e; exact pos (Mx.rk_eq_zero.2 (Matrix.ext e))
  obtain ⟨p, on, val⟩ : ∃ p, Lies T.reserved p ∧ (inner R).on c m a a 1 i l = N.splits.loc c m (κ p) :=
    ⟨_, ((R a j.1).lies i l).2.2.mono N.infinite.2, congrArg (c.loc m) (congrFun₂ ((ι_act R (.one j.1)).trans (congrArg (Matrix.map · N.Φ) (R a j.1).mat_one)) i l)⟩
  obtain ⟨r, reg⟩ := OpField.regular p
  obtain ⟨k, many⟩ := exists_lt_nsmul (norm_pos_iff.2 fun z : p * r = 0 => ne (by rw [val, ← reg, z]; simp)) ‖(1 : Up Y.C)‖
  obtain ⟨⟨v, w, sum⟩, U, sub, count, on⟩ := And.intro (exists_spread (r := k) (f := p * r) (mul_one 1) (by rw [← mul_assoc, reg]) (by simpa using many.le)) on.exists_countable
  obtain ⟨g, fix, off⟩ := Free.exists_into count (Nominal.lies (r * w ·)) T.spare
  rw [← one_mul e, ← map_one ((N.splits.loc c m).comp κ), ← smul_one g, ← sum, Finset.smul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun t _ => ?_
  have := congrFun₂ (zero ((off.apply t).mono (Set.union_subset (Set.inter_subset_left.trans sub) Set.subset_union_right))) i l
  rw [Matrix.mul_diagonal, val] at this
  rw [mul_assoc, mul_assoc, smul_mul', smul_mul', on.fixed fix, map_mul, map_mul, mul_assoc, mul_assoc]; exact mul_eq_zero_of_right _ this

end FormsAsCovers.Summit.Prime.Yoneda.Sites
