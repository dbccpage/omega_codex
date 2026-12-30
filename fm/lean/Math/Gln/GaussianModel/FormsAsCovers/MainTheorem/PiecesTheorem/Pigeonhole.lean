import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.SingleStepProportion
import Gln.GaussianModel.FormsAsCovers.HallTheorem.PigeonholePrinciple

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology
open Finset hiding box
open FormsAsCovers.Tuples.Stable (box mem_box)

section
variable {L : Lin} [Tensor L] [Complete L] [Products L] {ι κ ν : Type} [Fintype κ] [Fintype ν] {η : ℝ} {S : Set Site}

theorem Matches.map {N : Lin} [Ranked N] {a : ι → κ ⊕ κ → Op L} {X Y R} (h : Matches a η X Y R) (f : Emb L N) :
    Matches (fun i l => (a i l).map f.toHom) η (f <| X ·) (f <| Y ·) (f R) := by
  have e {ν : Type} [Fintype ν] (X : ν → L.Sub Unit) : box (f <| X ·) = f (box X) := by simp [Stable.box]
  refine ⟨e X ▸ f.mono h.low, e Y ▸ f.mono h.high, by simpa only [Function.comp_def, e, ← Hom.map_map, ← Hom.map_comap, Emb.excess_hom_eq] using h.total, by simpa only [Function.comp_def, e, ← Hom.map_map, ← Hom.map_comap, Emb.excess_hom_eq] using h.onto,
    by simpa only [Function.comp_def, e, ← Hom.map_map, ← Hom.map_comap, Emb.excess_hom_eq] using h.injective, by simpa only [Function.comp_def, e, ← Hom.map_map, ← Hom.map_comap, Emb.excess_hom_eq] using h.single, fun i => ?_⟩
  let K {N : Lin} (a : κ ⊕ κ → Op N) (R : N.Sub (κ ⊕ κ)) := ((inter fun l : κ ⊕ κ => (a l).graph.comap (.pull (Sum.map (fun _ => l) fun _ => l))) ⊓ R.comap .snd).map .fst
  have mem {N : Lin} (a : κ ⊕ κ → Op N) R v : v ∈ K a R ↔ (fun l => a l (v l)) ∈ R :=
    ⟨fun ⟨w, ⟨x, y⟩, e⟩ => by convert Lin.Sub.mem_comap.1 y with l; simpa [← e, eq_comm] using mem_graph.1 (Lin.Sub.mem_comap.1 (Lin.Sub.mem_inter.1 x l)),
      fun m => ⟨Sum.elim v fun l => a l (v l), ⟨Lin.Sub.mem_inter.2 fun _ => by simp [mem_graph], by simpa⟩, by ext; simp⟩⟩
  obtain ⟨R', near, k⟩ := h.commutes i
  exact ⟨f R', by simpa, fun v m => (mem _ _ v).1 (by simpa only [K, Hom.map_map, Hom.map_inf, Hom.map_inter, Hom.map_comap, Op.graph_map] using f.mono (fun v m => (mem _ _ v).2 (k v m)) m)⟩

structure Packs (a : ι → κ → Op L) (X Y : κ → L.Sub Unit) (f : κ → Op L) (u : Option ι → Op L) : Prop where
  le : X ≤ Y
  ker {v} : v ∈ box Y → (∑ k, f k (v k) = 0 ↔ v ∈ box X)
  onto (w) : ∃ v ∈ box Y, ∑ k, f k (v k) = u none w
  fixed {v} : v ∈ box Y → u none (∑ k, f k (v k)) = ∑ k, f k (v k)
  keeps (i k) : Keeps (a i k) (Y k)
  comm (i) {v} : v ∈ box Y → ∑ k, f k (a i k (v k)) = u (some i) (∑ k, f k (v k))

theorem exists_packs {a : ι → Op L} {X Y : L.Sub Unit} (l : X ≤ Y) (x : ∀ i, Keeps (a i) X) (y : ∀ i, Keeps (a i) Y) {n : ℕ} (small : rk Y - rk X ≤ ((n : ℝ) + 1)⁻¹) :
    ∃ f u, Packs (κ := Fin (n + 1)) (fun i _ => a i) (fun _ => X) (fun _ => Y) f u := by
  obtain ⟨z, rfl⟩ := ker_surjective X
  obtain ⟨p, idem, rfl⟩ := exists_idem Y
  obtain ⟨E, -, size, units⟩ := Stable.exists_units (Op L) Set.countable_empty n
  have fix {v} (m : (fun _ => v) ∈ p.range) : p v = v := let ⟨w, e⟩ := Op.mem_range.1 m; e ▸ congr($idem w)
  obtain ⟨b, d, factor⟩ := exists_factor (x := z * p) (y := E 0 0) (by
    have := Stable.exc_img_eq_exc_pre z p.range ⊥
    rw [pre_bot, excess_of_ge₂ l, ← img_top, ← img_mul] at this; simp_all)
  obtain ⟨w, reg⟩ := OpField.regular (z * p)
  let f (k : Fin (n + 1)) := E k 0 * d * w * (z * p); let g (k : Fin (n + 1)) := p * w * b * E 0 k
  have mem k v : (fun _ => g k v) ∈ p.range := Op.mem_range.2 ⟨_, rfl⟩
  have back {v} (m : v ∈ box fun _ => p.range) k : z (g k (∑ j, f j (v j))) = z (v k) := by
    have e j : z * g k * f j = if k = j then z * p else 0 := by
      rw [show z * g k * f j = z * p * w * (b * (E 0 k * E j 0) * d) * w * (z * p) by simp only [f, g, mul_assoc], units _ _ _ _ k.is_le j.is_le]
      by_cases c : k = j <;> simp [c, Fin.val_inj, factor, reg]
    simpa [DFunLike.ite_apply, fix (mem_box.1 m k)] using sum_congr (s₁ := univ) rfl fun j _ => congr($(e j) (v j))
  have same {v v'} (m : v ∈ box fun _ => p.range) (m' : v' ∈ box fun _ => p.range) (e : ∀ k, z (v k) = z (v' k)) : ∑ k, f k (v k) = ∑ k, f k (v' k) := by
    simp [f, fix (mem_box.1 m _), fix (mem_box.1 m' _), e]
  clear_value f g
  refine ⟨f, fun i => ∑ k, f k * i.elim 1 a * g k, fun _ => l, fun {v} m => ⟨fun e => mem_box.2 fun k => by simp [← back m, e], fun k => ?_⟩,
    fun v => ⟨(g · v), mem_box.2 (mem · v), by simp⟩, fun m => ?_, fun i _ => y i, fun i v m => ?_⟩
  · simpa using same m (zero_mem _) (by simpa using k)
  · simpa [-map_sum] using same (mem_box.2 (mem · _)) m (back m)
  obtain ⟨r, e⟩ := keeps_ker.1 (x i)
  simpa [-map_sum] using same (mem_box.2 fun k => keeps_iff.1 (y i) _ (mem_box.1 m k)) (mem_box.2 fun k => keeps_iff.1 (y i) _ (mem k (∑ j, f j (v j)))) fun k =>
    (congr($e _).trans (congrArg r (back m k).symm)).trans congr($e.symm _)

theorem Packs.mean {κ : ν → Type} [∀ l, Fintype (κ l)] {a : ν → ι → Op L} {X Y : ν → L.Sub Unit} {f : ∀ l, κ l → Op L} {u : ν → Option ι → Op L}
    (h : ∀ l, Packs (κ := κ l) (fun i _ => a l i) (fun _ => X l) (fun _ => Y l) (f l) (u l))
    {q z : ν → Op L} {θ : ν → (Op L)ˣ} (orth : OrthogonalIdempotents q) (conj : ∀ l, q l * θ l = θ l * z l) (idem : ∀ l, z l * z l = z l)
    (near : ∀ l, (∀ k, Lies S (f l k)) ∧ (∀ i, Lies S (u l i)) ∧ (∀ i, Lies S (a l i)) ∧ On S (Y l)) (far : ∀ l, Lies Sᶜ (z l) ∧ Lies Sᶜ (θ l).1) :
    Packs (fun i (k : Σ l, κ l) => a k.1 i) (fun k => X k.1 ⊓ (z k.1).range) (fun k => Y k.1 ⊓ (z k.1).range) (fun k => θ k.1 * f k.1 k.2) fun i => ∑ l, u l i * q l := by
  classical
  have comm {x y : Op L} (a : Lies S x) (b : Lies Sᶜ y) v : x (y v) = y (x v) := congr($(Apart.commute ⟨S, a, b⟩) v)
  have fix l v : (fun _ => v) ∈ (z l).range ↔ z l v = v := ⟨fun m => let ⟨w, e⟩ := Op.mem_range.1 m; e ▸ congr($(idem l) w), fun e => Op.mem_range.2 ⟨v, e⟩⟩
  have mem (X : ν → L.Sub Unit) v : v ∈ box (fun k : Σ l, κ l => X k.1 ⊓ (z k.1).range) ↔ (∀ l, (v ⟨l, ·⟩) ∈ box fun _ => X l) ∧ ∀ l k, z l (v ⟨l, k⟩) = v ⟨l, k⟩ := by
    simp only [mem_box, Lin.Sub.mem_inf, fix, Sigma.forall, forall_and]
  have part {v : (Σ l, κ l) → L.M} (e : ∀ l k, z l (v ⟨l, k⟩) = v ⟨l, k⟩) l : q l (∑ k, (θ k.1 * f k.1 k.2 : Op L) (v k)) = (θ l).1 (∑ k, f l k (v ⟨l, k⟩)) := by
    have step j k : q l ((θ j).1 (f j k (v ⟨j, k⟩))) = if l = j then (θ j).1 (f j k (v ⟨j, k⟩)) else 0 := by
      rw [← e, comm ((near j).1 k) (far j).1, ← show ∀ v, q j ((θ j).1 v) = (θ j).1 (z j v) from fun v => congr($(conj j) v), ← Op.mul_apply (x := q l), orth.mul_eq]
      split <;> simp [*]
    simp [Fintype.sum_sigma, step]
  have act {v : (Σ l, κ l) → L.M} (e : ∀ l k, z l (v ⟨l, k⟩) = v ⟨l, k⟩) i :
      (∑ l, u l i * q l : Op L) (∑ k, (θ k.1 * f k.1 k.2 : Op L) (v k)) = ∑ l, (θ l).1 (u l i (∑ k, f l k (v ⟨l, k⟩))) := by
    rw [Op.sum_apply]; exact sum_congr rfl fun l _ => by rw [Op.mul_apply, part e, comm ((near l).2.1 i) (far l).2]
  refine ⟨fun k => inf_le_inf_right _ ((h k.1).le k.2), fun {v} m => ?_, fun w => ?_, fun {v} m => ?_,
    fun i k => ((h k.1).keeps i k.2).inf (keeps_iff.2 fun v => by simp +contextual only [fix, ← comm ((near _).2.2.1 i) (far _).1, implies_true]), fun i v m => ?_⟩
  · obtain ⟨m, e⟩ := (mem ..).1 m
    simp only [mem, e, implies_true, and_true, ← fun l => (h l).ker (m l)]
    exact ⟨fun n l => (Op.isUnit_iff_bijective.1 (θ l).isUnit).1 (by rw [← part e, n, _root_.map_zero, _root_.map_zero]), fun n => by simp [Fintype.sum_sigma, ← map_sum, n]⟩
  · choose v m e using fun l => (h l).onto ((θ l)⁻¹.1 w)
    refine ⟨fun k => z k.1 (v k.1 k.2), (mem ..).2 ⟨fun l => mem_box.2 fun k => keeps_iff.1 (keeps_of_lies (near l).2.2.2 (far l).1) _ (mem_box.1 (m l) k), fun l k => congr($(idem l) _)⟩, ?_⟩
    simp [Fintype.sum_sigma, comm ((near _).1 _) (far _).1, ← map_sum, e, fun l => (θ l).eq_mul_inv_iff_mul_eq.2 (conj l), comm ((near _).2.1 _) (far _).1, comm ((near _).2.1 _) (far _).2]
  · obtain ⟨m, e⟩ := (mem ..).1 m
    rw [act e]; simp only [fun l => (h l).fixed (m l)]; simp [Fintype.sum_sigma]
  obtain ⟨m, e⟩ := (mem ..).1 m
  rw [act e]; simp only [← fun l => (h l).comm i (m l)]; simp [Fintype.sum_sigma]

theorem Packs.matches {a : ι → κ → Op L} {X Y : Bool → κ → L.Sub Unit} {f : Bool → κ → Op L} {u : Bool → Option ι → Op L} (h : ∀ s, Packs a (X s) (Y s) (f s) (u s)) {Φ Q : Bool → Op L}
    (unit : ∀ s, Q s * u s none = u s none) (inv : ∀ s, ‖Φ (!s) * Φ s - Q s‖ ≤ η) (comm : ∀ i, ‖Φ true * u true i - u false i * Φ true‖ ≤ η) :
    ∃ R, Matches (fun i => Sum.elim (a i) (a i)) (2 * η) (Sum.elim (X true) (X false)) (Sum.elim (Y true) (Y false)) R := by
  have pos := (norm_nonneg _).trans (inv true)
  have cut {ν : Type} [Fintype ν] {A B : L.Sub ν} (z : Op L) (g : ν → Op L) (k : ∀ v ∈ A, z (∑ k, g k (v k)) = 0 → v ∈ B) (l : ‖z‖ ≤ 2 * η) : exc A B ≤ 2 * η := by
    let φ := Stable.matMap fun (_ : Unit) k => z * g k
    have e v : φ v = fun _ => z (∑ k, g k (v k)) := by ext; simp [φ]
    have := rk_mono (show φ.image A ≤ z.range from fun _ m => by obtain ⟨v, -, rfl⟩ := φ.mem_image.1 m; exact Op.mem_range.2 ⟨_, (congrFun (e v) ()).symm⟩)
    linarith [excess_eq_rank_sub_rank_inf₂ A B, rk_mono (show A ⊓ φ.ker ≤ A ⊓ B from fun v m => ⟨m.1, k v m.1 (congrFun ((e v).symm.trans (by simpa [Lin.Map.ker] using m.2)) ())⟩), φ.rk_image A, excess_eq_rank_sub_rank_inf₂ A φ.ker, Op.rk_range (x := z)]
  let R := (box (Y true)).prod (box (Y false)) ⊓ Op.null fun _ : Unit => Sum.elim (Φ true * f true ·) (-f false ·)
  have mem v w : Sum.elim v w ∈ R ↔ v ∈ box (Y true) ∧ w ∈ box (Y false) ∧ Φ true (∑ k, f true k (v k)) = ∑ k, f false k (w k) := by simp [R, add_neg_eq_zero, and_assoc]
  have mem' {v} (m : v ∈ R) := (mem (v ∘ .inl) (v ∘ .inr)).1 (by simpa)
  have fixed {s v} (m : v ∈ box (Y s)) : Q s (∑ k, f s k (v k)) = ∑ k, f s k (v k) := (h s).fixed m ▸ congr($(unit s) _)
  clear_value R
  refine ⟨R, fun v m => ?_, fun v m => mem_box.2 (Sum.rec (mem_box.1 (mem' m).1) (mem_box.1 (mem' m).2.1)), cut _ (f true) (fun v m e => ?_) ((comm none).trans (by linarith)),
    cut ((Φ true * u true none - u false none * Φ true) * Φ false + u false none * (Φ true * Φ false - Q false)) (f false) (fun v m e => ?_)
      (by grw [norm_add_le, rank_mul_le_left, rank_mul_le_right, comm, show ‖Φ true * Φ false - _‖ ≤ η from inv false, two_mul]),
    cut _ (f true) (fun v m e => ?_) ((inv true).trans (by linarith)), cut 0 0 (fun v m _ => ?_) (by simpa), fun i =>
    ⟨R ⊓ Op.null fun _ : Unit => Sum.elim ((Φ true * u true i - u false i * Φ true) * f true ·) 0, cut _ (Sum.elim (f true) 0)
      (fun v m e => ⟨m, Op.mem_null.2 (by simpa using e)⟩) ((comm (some i)).trans (by linarith)), fun v ⟨m, e⟩ => ?_⟩⟩
  · have ⟨x, y⟩ : v ∘ .inl ∈ box (X true) ∧ v ∘ .inr ∈ box (X false) := by simpa using m
    have le {s v} (m : v ∈ box (X s)) : v ∈ box (Y s) := mem_box.2 fun k => (h s).le k (mem_box.1 m k)
    simpa using (mem _ _).2 ⟨le x, le y, by rw [((h _).ker (le x)).2 x, ((h _).ker (le y)).2 y, _root_.map_zero]⟩
  · obtain ⟨w, n, k⟩ := (h false).onto (Φ true (∑ k, f true k (v k)))
    exact ⟨_, (mem v w).2 ⟨m, n, by simpa [-map_sum, sub_eq_zero, (h true).fixed m, k] using e⟩, by ext; simp⟩
  · obtain ⟨w, n, k⟩ := (h true).onto (Φ false (∑ k, f false k (v k)))
    exact ⟨_, (mem w v).2 ⟨n, m, by simpa [-map_sum, sub_eq_zero, (h false).fixed m, fixed (s := false) m, k] using e⟩, by ext; simp⟩
  · obtain ⟨n, -, k⟩ := (mem v 0).1 (by simpa using m)
    exact ((h _).ker n).1 (by simpa [-map_sum, k, fixed n] using e)
  · obtain ⟨-, n, k⟩ := (mem 0 v).1 (by simpa using m)
    exact ((h _).ker n).1 (by simpa using k.symm)
  obtain ⟨x, y, k⟩ := mem' m
  have keeps {s v} (m : v ∈ box (Y s)) := mem_box.2 fun k => keeps_iff.1 ((h s).keeps i k) _ (mem_box.1 m k)
  convert (mem _ _).2 ⟨keeps x, keeps y, by rw [(h _).comm i x, (h _).comm i y, ← k]; simpa [sub_eq_zero] using Op.mem_null.1 e ()⟩ with (_ | _) <;> rfl

theorem exists_conjugate_off (c : S.Countable) {e f : Op L} (i : e * e = e) (j : f * f = f) (r : ‖e‖ = ‖f‖) (a : Lies Sᶜ e) (b : Lies Sᶜ f) :
    ∃ θ : (Op L)ˣ, e * θ = θ * f ∧ Lies Sᶜ θ.1 := by
  obtain ⟨u, unit, k⟩ := exists_conjugate i j r
  obtain ⟨T, x, cT, a⟩ := a.exists_countable; obtain ⟨U, y, cU, b⟩ := b.exists_countable; obtain ⟨W, -, cW, l⟩ := (Nominal.lies u).exists_countable
  obtain ⟨g, fix, d⟩ := exists_away (cT.union cU) c cW (Set.subset_compl_iff_disjoint_right.1 (Set.union_subset x y))
  exact ⟨(unit.map (MulSemiringAction.toRingHom _ _ g)).unit, by simpa [smul_mul', a.fixed fun s m => fix s (.inl m), b.fixed fun s m => fix s (.inr m)] using congr(g • $k),
    (l.image g).mono d.subset_compl_left⟩

theorem exists_multiple {x : ℝ} (p : 0 < x) (l : x ≤ 1) : ∃ k : ℕ, (k + 1) * x ∈ Set.Icc (1 / 2) 1 := by
  have a := Nat.floor_le (sub_nonneg.2 ((one_le_div p).2 l)); have b := Nat.lt_floor_add_one (1 / x - 1)
  rw [le_sub_iff_add_le, le_div_iff₀ p] at a; rw [sub_lt_iff_lt_add, div_lt_iff₀ p] at b
  exact ⟨_, by nlinarith [Nat.cast_nonneg (α := ℝ) ⌊1 / x - 1⌋₊], a⟩

theorem exists_large {u : ι → ν → Op L} (h : Hall.Relation S u η) (ep : η ∈ Set.Ioc 0 1) (c : S.Countable) (near : ∀ i l, Lies S (u i l)) :
    ∃ r : Hall.Relation S u η, 1 ≤ 6 * ‖∑ l, r.q true l‖ := by
  classical
  have mp := pos_of_mul_pos_right ((norm_nonneg _).trans_lt (h.inverse true)) ep.1.le
  have on s : On Sᶜ (∑ l, h.q s l).range := Class.map _ (Op.lies_iff.1 ((lying _ _).sum_mem fun l _ => h.lies s l))
  obtain ⟨e, idem, range, far⟩ := exists_idem_off c (show On Sᶜ ((∑ l, h.q true l).range ⊔ (∑ l, h.q false l).range) by have := on true; have := on false; in_class)
  have left s : e * ∑ l, h.q s l = ∑ l, h.q s l := Op.ext fun v => (Op.mem_range_idem (v := fun _ => _) idem).1 <|
    (show (∑ l, h.q s l).range ≤ e.range by cases s <;> simp [range]) (Op.mem_range.2 ⟨v, rfl⟩)
  have size : ‖∑ l, h.q true l‖ ≤ ‖e‖ ∧ ‖e‖ ≤ ‖∑ l, h.q true l‖ + ‖∑ l, h.q false l‖ := by simp only [← Op.rk_range, range]; exact ⟨rk_mono le_sup_left, rk_sup_le ..⟩
  obtain ⟨k, lo, hi⟩ := exists_multiple (mp.trans_le size.1) (Laurent.rank_le_one e)
  obtain ⟨α, β, ⟨off, off'⟩, prod⟩ : ∃ α β : Fin (k + 1) → Op L, (Lies Sᶜ α ∧ Lies Sᶜ β) ∧ ∀ i j, β i * α j = if i = j then e else 0 := by
    obtain ⟨E, -, r, units⟩ := Stable.exists_units (Op L) c k
    obtain ⟨b, d, factor⟩ := exists_factor (x := e) (y := E 0 0) (by simpa [r] using (le_div_iff₀' (by positivity)).2 hi)
    obtain ⟨T, out, cT, l⟩ := far.exists_countable; obtain ⟨W, -, cW, w⟩ := (Nominal.lies (fun j : Fin (k + 1) => E j 0 * d, fun j : Fin (k + 1) => b * E 0 j)).exists_countable
    obtain ⟨g, fix, x⟩ := exists_away cT c cW (Set.subset_compl_iff_disjoint_right.1 out)
    refine ⟨_, _, lies_prod.1 ((w.image g).mono x.subset_compl_left), fun i j => ?_⟩
    dsimp; rw [← smul_mul', ← mul_assoc, mul_assoc b, units _ _ _ _ i.is_le j.is_le]
    by_cases q : i = j <;> simp [q, Fin.val_inj, factor, l.fixed fix]
  obtain ⟨ψ, def'⟩ : ∃ ψ : Op L →+ Op L, ∀ x, ψ x = ∑ j, α j * x * β j := ⟨.mk' (fun x => ∑ j, α j * x * β j) (by simp [mul_add, add_mul, sum_add_distrib]), fun _ => rfl⟩
  have term x {y} (q : e * y = y) i j : α i * x * β i * (α j * y * β j) = if i = j then α i * (x * y) * β i else 0 := by
    rw [show _ * (α j * y * β j) = α i * (x * (β i * α j * y)) * β j by simp only [mul_assoc], prod]; split <;> simp [*]
  have mul x {y} (q : e * y = y) : ψ x * ψ y = ψ (x * y) := by simp [def', sum_mul_sum, term x q]
  have eq s l : e * h.q s l = h.q s l := by rw [← show (∑ l, h.q s l) * h.q s l = h.q s l by simp [sum_mul, (h.idem s).mul_eq], ← mul_assoc, left]
  have eΦ s : e * h.Φ s = h.Φ s := by rw [← h.corner, ← mul_assoc, ← mul_assoc, left]
  have comm i l {x} (o : Lies Sᶜ x) : u i l * x = x * u i l := Apart.commute ⟨S, near i l, o⟩
  have total : ‖ψ (∑ l, h.q true l)‖ = (k + 1) * ‖∑ l, h.q true l‖ := by
    have i := ((h.idem true).isIdempotentElem_sum (s := univ)).eq; have q := left true
    generalize ∑ l, h.q true l = Q at i q
    have r j : ‖α j * Q * β j‖ = ‖Q‖ := le_antisymm (by grw [rank_mul_le_left, rank_mul_le_right]) <| by
      conv_lhs => rw [show Q = β j * (α j * Q * β j) * (α j * Q) by simp [← mul_assoc, prod, q, mul_assoc _ (β j), mul_assoc Q e, i]]
      grw [rank_mul_le_left, rank_mul_le_right]
    rw [def', norm_sum_orth (OrthogonalIdempotents.iff_mul_eq.2 fun a b => by rw [term _ q, i])]; simp [r]
  have small {x} (l : ‖x‖ < η * ‖∑ l, h.q true l‖) : ‖ψ x‖ < η * ‖ψ (∑ l, h.q true l)‖ := by
    grw [total, def', norm_sum_le, sum_le_card_nsmul _ _ ‖x‖ fun _ _ => by grw [rank_mul_le_left, rank_mul_le_right]]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, mul_left_comm η]; gcongr
  refine ⟨⟨h.side, fun s l => ψ (h.q s l), fun s => ψ (h.Φ s), fun s => OrthogonalIdempotents.iff_mul_eq.2 fun a b => by simp [mul _ (eq ..), (h.idem s).mul_eq, apply_ite ψ],
    fun s l => def' _ ▸ (lying _ _).sum_mem fun j _ => mul_mem (mul_mem (lies_pi.1 off j) (h.lies s l)) (lies_pi.1 off' j), fun n => by simp [h.zero n],
    fun s => by simp only [← map_sum, mul _ (eΦ s), mul _ (left s), h.corner], fun s => by simpa only [← map_sum, mul _ (eΦ s), map_sub] using small (h.inverse s), fun s i => ?_⟩, ?_⟩
  · have lin l x : u i l * ψ x = ψ (u i l * x) := by simp only [def', mul_sum, ← mul_assoc, comm i l (lies_pi.1 off _)]
    have q : e * ∑ l, u i l * h.q s l = ∑ l, u i l * h.q s l := by simp only [comm i _ (h.lies ..), mul_sum, ← mul_assoc, eq]
    simpa only [lin, ← map_sum, mul _ q, mul _ (eΦ s), map_sub] using small (h.comm s i)
  have : ‖h.Φ true * h.Φ false‖ ≤ ‖∑ l, h.q true l‖ := by grw [rank_mul_le_left, ← h.corner, rank_mul_le_right]
  have i : ‖h.Φ true * _ - _‖ < _ := h.inverse false
  simp only [← map_sum, total]
  linear_combination 2 * lo + 2 * (k + 1) * (size.2 + norm_le_norm_add_norm_sub (h.Φ true * h.Φ false) (∑ l, h.q false l) + this + i.le + ‖∑ l, h.q true l‖ * ep.2)

end

theorem exists_weights (K : ℝ) (ι : Type) [Finite ι] {C α η : ℝ} (cp : 0 < C) (ap : 0 < α) (ep : η ∈ Set.Ioc 0 1) : ∃ R : ℕ, ∀ᶠ ζ in 𝓝[>] 0,
    ∀ {B : Ground} {I J N ν : Type} [Countable I] [Countable J] [Fintype ν] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {A' : B.Tame 𝒰} {V : N → Tuple A}
      {t : ∀ n, (V n).Test C} {n : ν → N} {π : ν → I → J} (h : ∀ l, 𝒰.map (π l) = 𝒮) {X Y : ν → _}, AreDeterminedTests A t ι η α → B.SplitsAt 𝒮 → B.SplitsAt 𝒰 → A'.Contains A → RamanujanBound.HardWith A'.L K →
      R ≤ Fintype.card ν → (∀ l, (V (n l)).IsStep ζ (X l) (Y l)) → ∀ r ≥ 3, ∃ w : ν → ℝ, 0 < ∑ l, |w l| ∧
      ∀ c : B.Cell 𝒰, c.Within r → |∑ l, w l * (t (n l)).score (X l) (Y l) (c.along (π l) (h l))| ≤ 3 * α * ∑ l, |w l| := by
  obtain ⟨R, H⟩ := Hall.exists_relation K (Option ι) ep.1
  refine ⟨R, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos ep.1), Ioo_mem_nhdsGT (show 0 < α / (15 * C) by positivity)] with ζ ⟨zp, ze⟩ ⟨_, za⟩ B I J N ν _ _ _ 𝒰 𝒮 A A' V t n π h X Y
    robust splits splits' big hard many step ρ three
  classical
  let e l := Ground.Tame.Contains.hom big (h l) 1
  have copies l : ∃ k : ℕ, (k + 1) * (rk (Y l) - rk (X l)) ∈ Set.Icc (1 / 2) 1 := by
    have p := (step l).pos
    have : rk (Y l) - rk (X l) ≤ 1 := by grw [le_top (a := Y l), ← rk_nonneg (X l)]; simp
    have a := Nat.floor_le (sub_nonneg.2 ((one_le_div p).2 this)); have b := Nat.lt_floor_add_one (1 / (rk (Y l) - rk (X l)) - 1)
    rw [le_sub_iff_add_le, le_div_iff₀ p] at a; rw [sub_lt_iff_lt_add, div_lt_iff₀ p] at b
    exact ⟨_, by nlinarith [Nat.cast_nonneg (α := ℝ) ⌊1 / (rk (Y l) - rk (X l)) - 1⌋₊], a⟩
  choose k lo hi using copies
  obtain ⟨a, letters, robust⟩ := robust (Fintype.card (Σ l, Fin (k l + 1))) (univ.image n) ρ
  choose T x using fun l => (step l).left.1.isSub; choose U y using fun l => (step l).right.1.isSub
  have val l (x : Op A.L) : x.map (e l).toSitedFieldEmbedding.toHom = e l x := Op.graph_inj.1 (by simp)
  have keeps {l T Z} (z : (V (n l)).IsSubOn T Z) i : Keeps (e l (a (n l) i)) ((e l).toSitedFieldEmbedding Z) :=
    val .. ▸ (z.keeps _ (letters _ i).1 ((letters _ i).2.mono z.2.subset_compl_right)).up (e l).toSitedFieldEmbedding
  choose f u packs using fun l => exists_packs ((e l).toSitedFieldEmbedding.mono (step l).le) (keeps (x l)) (keeps (y l)) (n := k l) (by simpa using (le_div_iff₀' (by positivity)).2 (hi l))
  obtain ⟨S, -, cS, near⟩ := (Nominal.lies (Sum.elim (Sigma.uncurry f) (Sum.elim u.uncurry fun p : ν × ι => e p.1 (a (n p.1) p.2)))).exists_countable
  replace cS := cS.union (B.countable.union (Set.countable_iUnion fun l => (x l).1.union (y l).1))
  have : Maass.IsRich A'.L := ⟨Products.out.rich⟩
  obtain ⟨rel, fat⟩ := exists_large (H hard many cS fun i l => u l i).some ep cS fun i l => (lies_pi.1 near (.inr (.inl (l, i)))).mono Set.subset_union_left
  have weight s l : ∃ (z : Op A.L) (θ : (Op A'.L)ˣ), z * z = z ∧ ‖z‖ = ‖rel.q s l‖ ∧ Lies _ z ∧ rel.q s l * θ = θ * e l z ∧ Lies _ θ.1 :=
    let ⟨Z, _, o, r⟩ := FormsAsCovers.Labels.Steps.exists_smaller (X := (⊤ : A.L.Sub Unit)) cS (Class.top _) (norm_nonneg (rel.q s l)) (by simpa using Laurent.rank_le_one _)
    let ⟨z, i, range, far⟩ := exists_idem_off cS o
    have r : ‖z‖ = ‖rel.q s l‖ := by simpa [← range] using r
    let ⟨θ, h⟩ := exists_conjugate_off cS ((rel.idem s).idem l) (IsIdempotentElem.map i (e l)) (by simp [r]) (rel.lies s l) ((e l).lies_iff.2 far)
    ⟨z, θ, i, r, far, h⟩
  choose z θ idem size far conj far' using weight
  replace near i := (lies_pi.1 near i).mono (Set.subset_union_left (t := B.sites ∪ ⋃ l, T l ∪ U l))
  have sub l : B.sites ∪ T l ⊆ S ∪ (B.sites ∪ ⋃ l, T l ∪ U l) ∧ B.sites ∪ U l ⊆ S ∪ (B.sites ∪ ⋃ l, T l ∪ U l) :=
    ⟨fun _ m => .inr (m.imp_right fun m => Set.mem_iUnion.2 ⟨l, .inl m⟩), fun _ m => .inr (m.imp_right fun m => Set.mem_iUnion.2 ⟨l, .inr m⟩)⟩
  have mean s := Packs.mean packs (rel.idem s) (conj s) (fun l => IsIdempotentElem.map (idem s l) (e l)) (fun l => ⟨fun j => near (.inl ⟨l, j⟩), fun i => near (.inr (.inl (l, i))),
    fun i => near (.inr (.inr (l, i))), (e l).toSitedFieldEmbedding.on (On.mono (y l).lies ((Set.union_subset_union_left _ Set.subset_union_left).trans (sub l).2))⟩)
    fun l => ⟨(e l).lies_iff.2 (far s l), far' s l⟩
  have total s : ∑ l, ‖rel.q s l‖ = ‖∑ l, rel.q s l‖ := (norm_sum_orth (rel.idem s)).symm
  let m := ‖∑ l, rel.q true l‖
  have mp : 0 < m := pos_of_mul_pos_right ((norm_nonneg _).trans_lt (rel.inverse true)) ep.1.le
  let w s l := (k l + 1) * (rk (Y l) - rk (X l)) * ‖rel.q s l‖
  have w0 s l : ‖rel.q s l‖ / 2 ≤ w s l := by linear_combination ‖rel.q s l‖ * lo l
  have each s : ∑ l, ‖rel.q s l‖ ≤ 2 * m := by
    have : ‖rel.Φ true * rel.Φ false‖ ≤ m := by grw [rank_mul_le_left, ← rel.corner, rank_mul_le_right]
    have i : ‖rel.Φ true * _ - _‖ < η * m := rel.inverse false
    rw [total]; cases s <;> nlinarith [norm_le_norm_add_norm_sub (rel.Φ true * rel.Φ false) (∑ l, rel.q false l), ep.2]
  have mass s : ∑ l, w s l + ∑ l, w (!s) l ≤ 3 * m := by
    have b s : ∑ l, w s l ≤ _ := sum_le_sum fun l _ => mul_le_of_le_one_left (norm_nonneg _) (hi l)
    cases s <;> simp only [Bool.not_true, Bool.not_false] <;> linarith [b true, b false, total true, each false]
  have large : m / 2 ≤ ∑ l, |w true l - w false l| := by
    simp only [m, ← total, sum_div]; gcongr with l
    cases c : rel.side l
    exacts [by simp [rel.zero (s := true) (a := l) (by simp [c])], (w0 ..).trans (by simpa [w, rel.zero (s := false) (a := l) (by simp [c])] using le_abs_self (w true l))]
  refine ⟨w true - w false, (half_pos mp).trans_le large, fun c within => ?_⟩
  suffices ∀ s, 2 * ∑ l, w (!s) l * (t (n l)).score (X l) (Y l) (c.along (π l) (h l)) ≤ 2 * ∑ l, w s l * (t (n l)).score (X l) (Y l) (c.along (π l) (h l)) + 3 * α * m by
    have x := this true; have y := this false
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, abs_le, Bool.not_true, Bool.not_false] at x y ⊢; constructor <;> nlinarith
  intro s
  obtain ⟨Θ, M⟩ := Packs.matches (Φ := fun b => rel.Φ (cond b s !s)) (Q := fun b => ∑ l, rel.q (cond b s !s) l) (η := η * m) (fun b => mean (cond b s !s))
    (fun b => by
      generalize cond b s (!s) = s
      rw [sum_congr rfl fun l _ => show u l none * _ = _ * u l none from Apart.commute ⟨_, near (.inr (.inl (l, none))), rel.lies s l⟩]
      simp [mul_sum, ← mul_assoc, sum_mul, (rel.idem _).mul_eq])
    (fun b => by cases b; exacts [by simpa using (rel.inverse !s).le, (rel.inverse s).le]) fun i => (rel.comm s i).le
  replace M := M.map (c.emb A')
  let j := Sum.elim (Sigma.fst (β := fun l => Fin (k l + 1))) (Sigma.fst (β := fun l => Fin (k l + 1)))
  let Z p := (z (cond p.isLeft s !s) (j p)).range
  have part s l := (t (n l)).spectator_step (c.along (π l) (h l)) splits cp.le (Z := (z s l).range) (x l) (y l) (step l).le (step l).left.2 (step l).right.2 (step l).top
    (by have := Op.lies_iff.1 ((far s l).mono (Set.compl_subset_compl.2 (Set.union_subset (sub l).1 (sub l).2))); unfold Op.range; in_class)
  simp only [Op.rk_range, size] at part
  choose limits rks reg value using part
  have emb l s (W : A.L.Sub Unit) : (c.along (π l) (h l)).emb A (W ⊓ (z s l).range) = c.emb A' ((e l).toSitedFieldEmbedding W ⊓ (e l (z s l)).range) := by
    rw [← OpHom.toFEmb_range, ← Hom.map_inf, Ground.Tame.Contains.emb_along]
  have off s l : c.Off B.sites (c.emb A' (e l (z s l)).range) := by
    obtain ⟨W, out, cW, o⟩ := ((e l).lies_iff.2 (far s l)).exists_countable
    refine ⟨W, cW, Set.disjoint_right.2 fun _ m n => out m (.inr (.inl n)), _, c.isSub_space cW (A'.ι.lies_iff.2 ((lying _ _).sub_mem (one_mem _) o)), ?_⟩
    rw [← c.part_ker, c.limit_part splits', ← Op.range_one_sub (IsIdempotentElem.map (idem s l) (e l)).one_sub, sub_sub_cancel]
  have sum s (g r : ν → ℝ) (b : ∀ l, g l ≤ r l * (rk (Y l) - rk (X l)) * ‖rel.q s l‖) : ∑ p : Σ l, Fin (k l + 1), g p.1 ≤ ∑ l, w s l * r l := by
    rw [Fintype.sum_sigma]; gcongr with l; simp [w]; linear_combination (k l + 1) * b l
  have both (g : Bool → ν → ℝ) {r : ℝ} (p : 0 ≤ r) (b : ∀ s l, g s l ≤ r * (rk (Y l) - rk (X l)) * ‖rel.q s l‖) : ∑ p, g (cond p.isLeft s !s) (j p) ≤ 3 * m * r := by
    grw [Fintype.sum_sum_type, ← mass s, add_mul, sum_mul, sum_mul]; exact add_le_add (sum s _ (fun _ => r) (b s)) (sum (!s) _ (fun _ => r) (b _))
  have := robust.limit (n ∘ j) c (π ∘ j) (fun p => h (j p)) (X := fun p => (c.along _ (h (j p))).emb A (X (j p) ⊓ Z p)) (Y := fun p => (c.along _ (h (j p))).emb A (Y (j p) ⊓ Z p))
    (R := c.emb A' Θ) (m := 2 * m) (by
      refine cast (congr(Matches (N := c.L) $(?_) $(?_) $(?_) $(?_) _)).symm M
      · ext i (p | p) : 2 <;> exact (((c.map_emb A' _).trans (Ground.Tame.Contains.act_along (A := A) big (h p.1) c _)).trans
          (((V _).isLocal (letters (n p.1) i).1).act_eq _)).symm
      · ring
      all_goals funext p; cases p <;> exact emb ..) le_rfl (by simp) ⟨within, by nlinarith [show 1 ≤ 6 * m from fat], trivial⟩ (by positivity) (c.based_emb 𝒰.map_id Θ)
    (fun p => ⟨(limits ..).1, (limits ..).2, ((c.along _ (h (j p))).emb A).mono (inf_le_inf_right _ (step _).le), ⊥, _, ⟨∅, by simp, by simp, _, .bot, by simp⟩, off (cond p.isLeft s !s) (j p),
      (emb ..).trans_le ((c.emb A').mono inf_le_right), inf_le_right.trans bot_le,
      by simpa [size] using (single_le_sum (fun l _ => norm_nonneg (rel.q (cond p.isLeft s !s) l)) (mem_univ (j p))).trans (each _)⟩)
    ((both _ zero_le_one fun s l => (rks s l).trans (by rw [one_mul])).trans (by linarith))
    ((both _ (r := 2 * ζ) (by positivity) fun s l => (reg s l).trans_eq (by ring)).trans (by nlinarith))
  have eq l : (t (n l)).val (c.along (π l) (h l)) (Y l) - (t (n l)).val (c.along (π l) (h l)) (X l) = (t (n l)).score (X l) (Y l) (c.along (π l) (h l)) * (2 * (rk (Y l) - rk (X l))) :=
    (div_mul_cancel₀ _ (by linarith [(step l).pos])).symm
  simp only [eq, abs_le] at value
  let g s l := (t (n l)).on (c.along (π l) (h l)) ((c.along _ (h l)).emb A (X l ⊓ (z s l).range)) ((c.along _ (h l)).emb A (Y l ⊓ (z s l).range))
  have p := sum s (g s) (fun l => (t (n l)).score (X l) (Y l) (c.along (π l) (h l)) * 2 + 5 * C * ζ) fun l => by linear_combination (value s l).2
  have q := sum (!s) (-g (!s) ·) (fun l => 5 * C * ζ - (t (n l)).score (X l) (Y l) (c.along (π l) (h l)) * 2) fun l => by linear_combination (value (!s) l).1
  change ∑ p : Σ l, Fin (k l + 1), g (!s) p.1 ≤ ∑ p : Σ l, Fin (k l + 1), g s p.1 + _ at this
  simp only [mul_add (w ..), mul_sub (w ..), sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_assoc, ← sum_mul] at p q
  rw [lt_div_iff₀ (by positivity)] at za
  linear_combination this + p + q + 5 * C * ζ * mass s + m * za

end FormsAsCovers.Summit.Prime
