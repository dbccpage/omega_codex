import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.TameLocalMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FreeSheaf

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {F P α β γ : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b c o : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {B : Ground} {A : B.Tame tripleUltrafilter} {s t : I → Y.Ring}

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)
local notation "𝐡" => Tests.Space.polar H

variable (T A) in
structure Sites extends Link A S.toTwin where
  site : Site ↪ Site
  range_site : Set.range site = B.rowsᶜ
  smul {g g' : 𝔖} : (∀ t ∈ B.rows, g' t = t) → (∀ t, g' (site t) = site (g t)) →
    ∃ G : 𝔖, (∀ t ∈ T.reserved, G t = t) ∧ (∀ t, T.free (g t) = G (T.free t)) ∧ ∀ x, Φ (G • x) = g' • Φ x
  κ : Y.flat.C →ₒ Op A.L
  κ_mem (c : Y.flat.C) : ∃ u : I → B.E, A.ι (κ c) = UltraPower.mk tripleUltrafilter u ∧ ∀ q, u q ∈ B.consts
  ι_κ (c : Y.flat.C) : A.ι (κ (QuaternionForms.move site c)) = Φ (𝐞 (QuaternionForms.move T.free c))
  (own few : Set Site)
  room : own ⊆ B.rows ∧ (B.rows \ own).Infinite
  infinite : few.Infinite ∧ few ⊆ T.reserved
  one {c : Up Y.C} : Lies few c → ∃ x, Lies own x ∧ A.ι (κ x) = Φ (𝐞 c)
  group : Subgroup B.G
  fixed (x : Up F) : ∃ u, Φ x = UltraPower.mk tripleUltrafilter u ∧ ∀ q, ∀ g ∈ group, B.act g (u q) = u q

variable (N : Sites T A)

variable (L) in
structure Sites.Row (a : Deg H) (k : ℕ) extends T.Sited L N.order a k where
  generates : T.Generates L a
  (U V : Matrix (Fin k) (Fin k) (Up Y.C))
  inv : V * U = P
  lies (i j) : Lies T.reserved (U i j) ∧ Lies T.reserved (V i j) ∧ Lies N.few ((U * P * V) i j)

variable [Serves Y.C F]

theorem Sites.nonempty_row {k} (g : T.Generates L a) (R : T.Frame L N.order a k) : Nonempty (N.Row L a k) := by
  obtain ⟨R⟩ := nonempty_sited R
  obtain ⟨Z, sub, count, on⟩ := (lies_pi.2 fun i => lies_pi.2 (R.lies_P i)).exists_countable
  obtain ⟨h, le⟩ : ∃ h : 𝔖, h '' Z ⊆ N.few :=
    let ⟨_, i⟩ := Set.countable_iff_exists_injOn.1 count
    (Site.exists_extend count ((Subtype.val_injective.comp N.infinite.1.natEmbedding.injective).comp_injOn i)).imp fun _ e =>
      Set.image_subset_iff.2 fun t m => Set.mem_of_eq_of_mem (s := N.few) (e t m) (Subtype.prop _)
  have idem : copy h R.P * copy h R.P = copy h R.P := by rw [← Matrix.map_mul, R.idem]
  obtain ⟨U, V, x, y, -⟩ := Mx.exists_equivalent idem R.idem (Mx.rk_map (Laurent.rank_smul h) _)
  obtain ⟨f, fix, l⟩ := Free.exists_into (count.union (count.image h)) (Nominal.lies fun i j => (U i j, V i j)) T.spare
  replace l := l.mono (Set.union_subset (Set.inter_subset_left.trans (Set.union_subset sub (le.trans N.infinite.2))) Set.subset_union_right)
  have e : copy f R.P = R.P := on.fixed (fix · <| .inl ·)
  have e' : copy f (copy h R.P) = copy h R.P := (on.image h).fixed (fix · <| .inr ·)
  refine ⟨R, g, copy f U, copy f V, by rw [← Matrix.map_mul, y]; exact e, fun i j => and_assoc.1 ⟨lies_prod.1 ((l.apply i).apply j), ?_⟩⟩
  rw [← e, ← Matrix.map_mul, ← Matrix.map_mul, ← y, ← mul_assoc, mul_assoc _ U, x, idem]
  exact (congrArg (Lies _) (congrFun₂ e' i j)).mpr ((((on.image h).mono le).apply i).apply j)

namespace Sites

def down (x : Matrix α β (Up F)) : Matrix α β (Op A.L) := x.map (Function.invFun A.ι ∘ N.Φ)

theorem _root_.FormsAsCovers.Summit.Prime.Joins.isFree (h : Joins a b s) (T : NearSectionPair H S) (o) : T.IsFree (a + o) (b + o) (QuaternionForms.move T.free s) :=
  ⟨let ⟨g, e⟩ := exists_move_eq T.free s; fun q => by rw [add_sub_add_right_eq_sub, e]; exact Y.hasSwaps.copy g (h.mem q),
    (lies_move _ (Nominal.lies s)).mono (Set.image_univ.trans_le T.off_free.subset_compl_right)⟩

variable {N} {k l n : ℕ}

theorem move_one (J) : QuaternionForms.move J (1 : I → Y.Ring) = 1 := (exists_move_eq J _).choose_spec.trans (smul_one _)

def Row.mat (R : N.Row L a k) (Q : N.Row L b l) (s : I → Y.Ring) := Q.U.map 𝐞 * sec R.1 Q.1 (QuaternionForms.move T.free s) * R.V.map 𝐞

theorem Row.mat_mem (R : N.Row L (a + o) k) (Q : N.Row L (b + o) l) (h : Joins a b s) (i j) : R.mat Q s i j ∈ N.ring ⊓ A.ι.toRingHom.range.comap N.Φ := by
  have const (c) : 𝐞 c ∈ N.ring ⊓ A.ι.toRingHom.range.comap N.Φ := ⟨N.mem_ring.2 (N.isLocal (N.order.const c)), N.const c⟩
  simp only [Row.mat, mul_apply, sec_eq _ _ (h.isFree T o)]
  exact sum_mem fun _ _ => mul_mem (sum_mem fun _ _ => mul_mem (const _) (Subring.mem_inf.2 ⟨Link.local_mat _ _ _ _ _, Link.tame_mat _ _ _ R.generates Q.generates _ _⟩)) (const _)

theorem Row.ι_down (R : N.Row L (a + o) k) (Q : N.Row L (b + o) l) (h : Joins a b s) : (N.down (R.mat Q s)).map A.ι = (R.mat Q s).map N.Φ :=
  Matrix.ext fun i j => Function.invFun_eq (R.mat_mem Q h i j).2

omit [Serves Y.C F] in
theorem Row.mat_one (R : N.Row L a k) : R.mat R 1 = (R.U * R.P * R.V).map 𝐞 := by rw [mat, move_one, sec_one, Matrix.map_mul, Matrix.map_mul]

open scoped Classical in
def inner {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a)) : Inner Y H A :=
  let act (a b s) : Matrix (Fin (n b)) (Fin (n a)) (Op A.L) := if h : Joins a b s then N.down ((R a h.1).mat (R b h.2) s) else 0
  have val {a b s} (h : Joins a b s) : (act a b s).map A.ι = ((R a h.1).mat (R b h.2) s).map N.Φ := by simp only [act, h, dite_true, Row.ι_down _ _ h]
  have inj {α β : Type} := Matrix.map_injective (m := α) (n := β) A.ι.injective
  { n, act, site := N.site, range_site := N.range_site, j := .id _, κ := N.κ, κ_mem := N.κ_mem, own := N.own, room := N.room, group := N.group
    add {a b s t} h k := inj <| by
      beta_reduce; rw [Matrix.map_add _ (map_add A.ι), val h, val k, val (s := s + t) ⟨h.1, h.2, fun q => add_mem (h.mem q) (k.mem q)⟩, ← Matrix.map_add _ N.Φ.map_add, Row.mat,
        ← map_move₂ T.free (· + ·) (fun g (s t : I → Y.Ring) => (smul_add g s t).symm), sec_add _ _ (h.isFree ..) (k.isFree ..), Matrix.mul_add, Matrix.add_mul]; rfl
    mul {a b c s t} h k := inj <| by
      beta_reduce; rw [Matrix.map_mul, val h, val k, val (k.mul h), ← Matrix.map_mul]
      simp only [Row.mat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((R b _).V.map _), ← Matrix.map_mul, Row.inv, ← sec_mul _ (R b h.2).1 _ (h.isFree ..) (k.isFree ..) ((k.mul h).isFree ..)
        (congrArg _ (map_move₂ T.free (· * ·) (fun g (s t : I → Y.Ring) => (smul_mul' g s t).symm) t s).symm), Matrix.mul_assoc, ← Matrix.mul_assoc ((R b _).P.map _), sec_eq _ _ (h.isFree ..), one_mat]
    null {a b s} h e := inj <| by
      have f := h.isFree T o
      have z : Y.seq (QuaternionForms.move T.free s) = 0 := let ⟨g, k⟩ := exists_move_eq T.free s; by rw [k, seq_smul, e, smul_zero]
      beta_reduce; rw [val h, Row.mat, add_eq_left.1 ((sec_add (R a h.1).1 (R b h.2).1 f f).symm.trans (sec_congr _ _ (f.add f) f (by rw [RingHom.map_add, z, add_zero])))]; simp
    isLocal h i j := (congrArg B.IsLocal (congrFun₂ (val h) i j)).mpr (N.mem_ring.1 (Row.mat_mem _ _ h i j).1)
    smul {a b s g g'} h rows site := Matrix.ext fun i j => A.ι.injective <| by
      obtain ⟨G, fix, free, same⟩ := N.smul rows site
      refine (congrFun₂ (val (h.smul g)) i j).trans (.trans (congrArg N.Φ ?_) ((same _).trans ((congrArg _ (congrFun₂ (val h) i j).symm).trans (A.ι.map_smul' ..).symm)))
      simp only [Row.mat, move_smul T.free free, sec_smul _ _ (h.isFree ..) fix, mul_apply, Finset.smul_sum, smul_mul', map_apply, ← map_smul 𝐞,
        (Row.lies ..).1.fixed fix, (Row.lies ..).2.1.fixed fix]; rfl
    const {a} c k := inj <| by
      have h : Joins a a (Y.const <| c ·) := ⟨k, k, fun _ => const_mem_sub ..⟩
      have off := (lies_move T.free (Nominal.lies (mk₃ (UltraPower.mk late <| c ·)))).mono (Set.image_univ.trans_le T.off_free.subset_compl_right)
      beta_reduce; rw [val h, Row.mat, sec_const (c := QuaternionForms.move T.free (mk₃ (UltraPower.mk late <| c ·))) _ (h.isFree ..) <| by
        rw [map_move _ Y.seq seq_smul, map_move _ (emb _ Y.flat.Fn) (OpHom.map_smul' _), seq_apply]; simp only [fn_const]; exact congrArg _ (emb_mk₃ _).symm]
      ext i j
      rw [map_apply (f := A.ι), Matrix.smul_apply, smul_eq_mul, map_mul, ← map_apply (f := A.ι) (M := act a a 1), val (.one k), Row.mat_one]
      refine .trans (congrArg N.Φ ?_) ((N.Φ.map_mul ..).trans (congrArg (· * _) (N.ι_κ _).symm))
      rw [Matrix.map_mul, Matrix.map_mul]
      simp only [mul_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, (commute_off (K := Up Y.C) off ((𝐞).lies_iff.2 (Row.lies ..).1)).left_comm]
    one {a} i j k := (N.one ((R a k).lies i j).2.2).imp fun _ h => ⟨h.1, A.ι.injective (h.2.trans (by rw [← map_apply (f := A.ι), val (.one k), Row.mat_one]; rfl))⟩
    fixed h i j := (N.fixed _).imp fun _ => .imp_left (congrFun₂ (val h) i j).trans }

variable {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))

theorem ι_act (h : Joins a b s) : ((inner R).act a b s).map A.ι = ((R a h.1).mat (R b h.2) s).map N.Φ := by
  simp only [inner, h, dite_true]; exact Row.ι_down _ _ h

theorem rk_one (k : Grand.Limit.IsConvex a.1) : Mx.rk ((inner R).act a a 1) = Mx.rk (R a k).P := by
  rw [← rk_hom A.ι, ι_act R (.one k)]
  refine (Mx.rk_map (φ := N.Φ) N.norm_Φ _).trans ?_
  rw [Row.mat_one]
  refine (rk_hom 𝐞 ((R a k).U * (R a k).P * (R a k).V)).trans <| ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)).antisymm (le_trans (le_of_eq ?_) ((Mx.rk_mul_le_left _ (R a k).U).trans (Mx.rk_mul_le_right (R a k).V _)))
  simp only [← mul_assoc, Row.inv]; rw [mul_assoc, Row.inv, (R a k).idem, (R a k).idem]

theorem isThick {r : Deg H → ℝ} (rank : ∀ a k, Mx.rk (R a k).P = r a) (size : ∀ a, n a = ⌈r a⌉₊) 
    (cont : ∀ e : Deg H, Grand.Limit.IsConvex e.1 → ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b : Deg H, a = e ∨ b = e → b = a + θ • 𝐡 → Grand.Limit.IsConvex a.1 → |r a - r b| ≤ ε)
    (onto : ∀ e : Deg H, Grand.Limit.IsConvex (e - o).1 → ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b s, a = e ∨ b = e → b = a + θ • 𝐡 → (∀ q, s q ∈ Y.all.sec ↑(b - a)) → IsUnit (Y.seq s) →
      Rk ⊤ (Free.act L a b (Y.seq s)).range ≤ .ofReal ε) : (inner R).IsThick := fun c e ε p => by
  obtain ⟨t, pos, η, z, h⟩ := N.exists_onto (T := T) (L := L) c ⌈r e + ε / 2⌉₊ (show 0 < ε / 4 by positivity)
  by_cases k : Grand.Limit.IsConvex e.1
  swap; · exact .of_forall fun _ _ _ _ _ h _ j => (k (h.elim (· ▸ j.1) (· ▸ j.2))).elim
  filter_upwards [self_mem_nhdsWithin, cont e k _ (half_pos p), onto (e + o + T.deg (t, t))
    (by rw [add_right_comm, add_sub_cancel_right]; exact k.add (T.isConvex (by simp [Prod.le_def, pos.le]))) η z] with θ θ0 near onto m a b s side eq j unit
  have f := j.isFree T o
  have close : |r a - r b| ≤ ε / 2 ∧ r b ≤ r e + ε / 2 := by
    specialize near a b side eq j.1
    refine ⟨near, ?_⟩; rcases side with rfl | rfl <;> linarith [(abs_le.1 near).1]
  specialize h (R a j.1).1.1 (R b j.2).1.1 (f.maps M) m ((size b).trans_le (Nat.ceil_mono close.2)) <| by
    rw [LinearMap.ext (Maps.lim_ofSeq L f.mem f.lies (Free.seq_mem f.mem (by rw [eq, add_sub_add_right_eq_sub, add_sub_cancel_left]; exact Divisors.smul_mem (le_of_lt θ0) H.2)))]
    refine onto (a + o + _) (b + o + _) _ (side.imp (congrArg (· + o + _)) (congrArg (· + o + _))) (by rw [eq]; abel) (by simpa using f.mem) ?_
    rw [map_move _ Y.seq seq_smul]; exact unit.map (moveHom T.free)
  have const {k} (x : Matrix (Fin k) (Fin k) (Up Y.C)) : N.Local (x.map 𝐞) := fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))
  have loc : N.Local _ := (Row.mat_mem (R a j.1) (R b j.2) j · ·|>.1)
  rw [show NearSectionPair.mat _ _ (f.maps M) = (R b j.2).V.map 𝐞 * (R a j.1).mat (R b j.2) s * (R a j.1).U.map 𝐞 by
    simp only [Row.mat, ← Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, sec_eq _ _ f]; rw [Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, one_mat, NearSectionPair.mat_one],
    Link.on_mul c m ((const _).mul loc) (const _), Link.on_mul c m (const _) loc] at h
  grw [Mx.rk_mul_le_left, Mx.rk_mul_le_right] at h
  have same : Mx.rk ((inner R).on c m a b s) = Mx.rk (N.on c m ((R a j.1).mat (R b j.2) s)) := congrArg (fun x => Mx.rk (Matrix.map x (c.loc m))) (ι_act R j)
  rw [rk_one R j.1, rk_one R j.2, same, rank, rank]; rw [rank] at h; linarith [(abs_le.1 close.1).2]

end FormsAsCovers.Summit.Prime.Yoneda.Sites
