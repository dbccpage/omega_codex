import Gln.GaussianModel.SteinbergRankThree.Picard.TorsionQuotient

namespace SteinbergRankThree.Picard
open GaussianFoundations Maass RankTwoForms Half Lam Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {U V : Set Site}

theorem dvd_of_range_le {e x : integers K V} (i : e.1 * e = e) (l : x.1.val.range ≤ e.1.val.range) : e ∣ x :=
  ⟨x, Subtype.ext <| Bop.ext <| Lin.Map.ext fun y => by
    obtain ⟨z, -, k⟩ := Lin.Map.mem_image.1 (l (Lin.Map.mem_image.2 ⟨y, trivial, rfl⟩))
    simpa [← k] using congr(Bop.val $i z).symm⟩

theorem image_val_mul (a b : Bop K) (X) : (a * b).val.image X = a.val.image (b.val.image X) := by rw [map_mul, Lin.Map.mul_eq_comp, Lin.Map.image_comp]

theorem exists_retraction (l : U ⊆ V) : ∃ r : Bop K → integers K V, (∀ x ∈ integers K U, r x = x) ∧ ∀ x, (r x).1.On U := by
  classical
  refine ⟨fun x => if m : x ∈ integers K U then ⟨x, m.1, m.2.mono l⟩ else 0, by simp +contextual, fun x => ?_⟩
  dsimp; split_ifs with m; exacts [m.2, .zero]

variable [AdicField σ K]

theorem basis_dilate {b e : Bop K} (i : e * e = e) (inj : ∀ x y, b * x = b * y ↔ e * x = e * y) (t) :
    (b * dilate K t).val.image e.val.range = b.val.range ∧ e.val.range ⊓ (b * dilate K t).val.ker = ⊥ := by
  have unit : dilate K t * dilate K (-t) = 1 := by simp [← dilate_add]
  constructor
  · rw [← image_val_mul, (commute_dilate t e).right_comm, (inj e 1).2 (by simpa), mul_one, image_val_mul]
    exact congrArg _ (Lin.Map.surjective_iff _ |>.1 fun y => ⟨(dilate K (-t)).val y, by simpa using congr(Bop.val $unit y)⟩)
  obtain ⟨z, -, -, k⟩ := Bop.exists_proj (b * dilate K t).val.ker
  have : b * dilate K t * z = 0 := Bop.ext <| Lin.Map.ext fun y => by simpa using k.le (Lin.Map.mem_image.2 ⟨y, trivial, rfl⟩)
  rw [mul_assoc, ← mul_zero b, inj, commute_dilate] at this
  replace this : e * z = 0 := by simpa [mul_assoc, unit] using congr($this * dilate K (-t))
  refine eq_bot_iff.2 fun y m => Lin.Sub.mem_bot.2 ?_
  obtain ⟨x, -, h⟩ := Lin.Map.mem_image.1 m.1
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (k.ge m.2)
  exact Eq.trans (by simpa [h] using congr(Bop.val $i x).symm) (by simpa using congr(Bop.val $this y))

theorem uniformiser_dvd {x y : integers K V} {w} (l : 1 ≤ w) (e : y = x.1 * dilate K (-w)) : uniformiser K V ∣ y := by
  refine ⟨⟨(Bop.power K 1)⁻¹.1 * y, ?_, (Bop.On.of_mul_eq_one (Bop.on_power V 1) (Units.mul_inv _)).mul y.2.2⟩,
    Subtype.ext (Units.mul_inv_cancel_left ..).symm⟩
  have : ‖(Bop.power K 1)⁻¹.1‖ ≤ (ℓ : ℝ) ^ (- -1 : ℝ) := Bop.norm_le_iff.2 <| by
    rw [Divisible, ← ValuedField.act_le_act_iff (ValuedField.scalarMap_bijective 1).1, ← Bop.val_power, ← ValuedField.act_mul, ← map_mul]; simp
  grw [e, norm_mul_le, norm_mul_dilate, x.2.1, one_mul, this, ← Real.rpow_add (mod_cast NeZero.pos ℓ)]
  exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_ell.le (by linarith)

variable {κ S α : Type} [Fintype κ] [DecidableEq κ] [CommRing S] [Finite α] {sec : (κ → ℕ) → AddSubgroup S} {D n : κ → ℕ} {x : ∀ j, Fin (n j) → S}

theorem Presented.exists_integral (P : Presented (integers K V) sec D) (cu : U.Countable) (cv : V.Countable) {O : _ → _ → S → Bop K} {Z : α → _ → K.Sub Unit}
    (b g c : (κ → ℕ) → Bop K) {ϖ w} (big : 1 ≤ w) (sites : ∀ a, (b a).On U ∧ (g a).On U ∧ (c a).On U)
    (inj : ∀ a ≤ D, ∀ x y, b a * x = b a * y ↔ P.op a a 1 * x = P.op a a 1 * y) (proj : ∀ a ≤ D, g a * c a = O a a 1)
    (small : ∀ a ≤ D, (P.op a a ϖ).1 = P.op a a 1 * dilate K (-w)) (splits : ∀ j, P.Splits (Pi.single j 1) (x j))
    (acts : ∀ {a d e s}, a + d = e → e ≤ D → s ∈ sec d → (O a e s).On U ∧ ‖c e * O a e s * g a‖ ≤ 1 ∧ O e e 1 * O a e s = O a e s ∧
      O a e s * O a a 1 = O a e s ∧ b e * P.op a e s = O a e s * b a ∧ ∀ i, (O a e s).val.image (Z i a) ≤ Z i e) :
    ∃ T : Set Site, T.Countable ∧ ∀ U' V', U ⊆ U' → T ⊆ V' → Nonempty (Integral sec D O (fun a => (b a).val.range) Z x ϖ U' V') := by
  choose q norm idem range using fun i a => Bop.exists_proj ((g a).val.preimage (Z i a))
  obtain ⟨T, ct, oq⟩ := Bop.exists_on_family fun a : _ × _ => q a.1 a.2
  refine ⟨U ∪ V ∪ T, (cu.union cv).union ct, fun U' V' sub le => ?_⟩
  simp only [Set.union_subset_iff] at le
  obtain ⟨t, bound⟩ : ∃ t, ∀ a ≤ D, ‖c a * b a * dilate K t‖ ≤ 1 := ((Set.finite_Iic D).eventually_all.2 fun a _ => by
    simpa using ((tendsto_rpow_atBot_of_base_gt_one ℓ one_lt_ell).const_mul ‖c a * b a‖).eventually_le_const (u := 1) (by simp)).exists (f := atBot)
  obtain ⟨r, val, off⟩ := exists_retraction (K := K) le.1.1
  have one {a} (k : a ≤ D) : (P.op a a 1).1 * P.op a a 1 = P.op a a 1 := by
    simpa using congr($(P.op_mul (add_zero a) (add_zero a) k P.one_mem P.one_mem).1).symm
  have back {a} (k : a ≤ D) : g a * (c a * b a) = b a := by
    rw [← mul_assoc, proj a k, ← (acts (add_zero a) k P.one_mem).2.2.2.2.1, (inj a k _ 1).2 ((one k).trans (mul_one _).symm), mul_one]
  have val_f {a} (k : a ≤ D) := val _ ⟨bound a k, ((sites a).2.2.mul (sites a).1).mul (by simp [dilate])⟩
  refine ⟨{ toPresented := P.map (Subring.inclusion fun _ m => ⟨m.1, m.2.mono le.1.2⟩)
            b a := b a * dilate K t
            g, c
            up a e s := r (c e * O a e s * g a)
            f a := r (c a * b a * dilate K t)
            p i a := ⟨q i a, norm i a, (oq (i, a)).mono le.2⟩
            «on» a := ⟨(sites a).2.1.mono sub, (sites a).2.2.mono sub, fun _ _ => (off _).mono sub⟩
            factor k := by rw [val_f k, ← mul_assoc, ← mul_assoc (g _), back k]; exact ⟨rfl, rfl⟩
            basis k := basis_dilate (one k) (inj _ k) t
            sub {a} i k := ?_
            comm {a d e s} h k m := ?_
            small {a} k := uniformiser_dvd (x := ⟨_, (P.op a a 1).2.1, (P.op a a 1).2.2.mono le.1.2⟩) big (small a k)
            splits j := (splits j).map _ }⟩
  · refine ⟨Lin.Map.image_le_iff.2 (range i a).le, le_trans (Lin.Map.image_le_iff.1 ?_) (range i a).ge⟩
    rw [← image_val_mul, proj a k]; exact (acts (add_zero a) k P.one_mem).2.2.2.2.2 i
  obtain ⟨o, norm, left, right, comm, through⟩ := acts h k m
  have l : a ≤ D := le_self_add.trans (h ▸ k)
  have up := val _ ⟨norm, ((sites e).2.2.mul o).mul (sites a).2.1⟩
  replace comm : b e * dilate K t * P.op a e s = O a e s * (b a * dilate K t) := by rw [(commute_dilate ..).right_comm, comm, mul_assoc]
  refine ⟨o.mono sub, comm, Subtype.ext ?_, fun i => dvd_of_range_le (idem i e) (le_trans (Lin.Map.image_le_iff.1 ?_) (range i e).ge)⟩
  · rw [Subring.coe_mul, Subring.coe_mul, val_f k, val_f l, up, mul_assoc (c e), mul_assoc (c e)]
    refine (congrArg _ comm).trans ?_
    conv_lhs => rw [← right, ← proj a l]
    simp only [mul_assoc]
  rw [← image_val_mul, Subring.coe_mul, up]
  simp only [← mul_assoc, proj e k, left]
  rw [image_val_mul, image_val_mul]
  exact ((Lin.Map.gc _).monotone_l (Lin.Map.image_le_iff.2 (range i a).le)).trans (through i)

end SteinbergRankThree.Picard
