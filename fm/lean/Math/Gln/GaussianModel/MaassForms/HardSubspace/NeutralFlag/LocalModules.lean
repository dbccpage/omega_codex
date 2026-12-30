import Gln.GaussianModel.Foundations.Cube.Centre.ShortLattices
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Orders

noncomputable section
namespace Maass.HardSubspace₂.View
open Filter Matrix GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Order
open GaussianFoundations.Cube (IsVolume Full)
variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {T : Letters s} {v : P → AbsoluteValue K ℝ} {D : ℝ}
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

scoped notation:max "pi " A:max s:max => shift (Matrix s s A) Empty

variable (Φ T v D) in
structure Given extends Volumes Φ T v D where
  spans : T.Spans

structure Model (G : Given Φ T v D) where
  w : AbsoluteValue K ℝ
  ε : ℝ
  bounded : Φ.Bounded w
  pos : 0 < ε
  fn : MatFun (Entry A s)
  is : IsVolume (leftOrder s Φ w ε) (rightOrder Φ T 1 w ε) fn
  short {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Entry A s)) : Full m → (∀ i k, m i k ∈ shorts A s) → fn m = G.vol m

structure Place (Φ : Coeffs K A) (T : Letters s) where
  w : AbsoluteValue K ℝ
  ε : ℝ
  bounded : Φ.Bounded w
  pos : 0 < ε
  spans : T.Spans

theorem Place.orders (ω : Place Φ T) : Orders (leftOrder s Φ ω.w ω.ε) (rightOrder Φ T 1 ω.w ω.ε) :=
  Volume.orders ω.bounded ω.pos zero_le_one ω.spans

def Place.order (ω : Place Φ T) : Order (Entry A s) where
  O := rightOrder Φ T 1 ω.w ω.ε
  Z :=
    { carrier := {z | ∃ e ≥ 0, pi A s e = z}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by rintro _ _ ⟨e, h, rfl⟩ ⟨e', h', rfl⟩; exact ⟨e + e', by positivity, shift_add ..⟩ }
  mem := by rintro _ ⟨e, h, rfl⟩; exact ω.orders.shift h
  comm := by rintro _ ⟨e, h, rfl⟩ x; exact (shift_comm ..).symm

theorem mem_locals (x : Entry A s) : x ∈ GaussianFoundations.Cube.locals _ _ :=
  induction x (zero_mem _) (fun _ _ => add_mem) fun a γ e => Subring.subset_closure ⟨a, 1, 1, e, by rw [Subsingleton.elim γ (loc 1 1)]⟩

theorem Place.clear (ω : Place Φ T) (a : Matrix ι κ (Entry A s)) :
    ∃ z ∈ ω.order.Z, ∀ i j, z * a i j ∈ ω.order.O := by
  obtain ⟨e, h0, h⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.2 fun i => eventually_all.2 fun j => ω.orders.bounded (mem_locals (a i j)))).exists
  exact ⟨_, ⟨e, h0, rfl⟩, h⟩

theorem Place.open_iff (ω : Place Φ T) {m : Matrix ι κ (Entry A s)} : ω.order.Open m ↔ Full m := by
  classical
  rw [Order.open_iff, full_iff]; constructor
  · rintro ⟨_, ⟨e, -, rfl⟩, a, ha, h⟩
    refine ⟨pi A s (-e) • a, fun _ _ => mem_locals _, ?_⟩
    rw [show m * pi A s (-e) • a = pi A s (-e) • (m * a) from Matrix.ext fun i j => by
        simp [mul_apply, Finset.mul_sum, ← mul_assoc, shift_comm (-e) (m i _)], h, smul_smul, ← shift_add]; simp
  · rintro ⟨a, ha, h⟩
    obtain ⟨z, hz, ha⟩ := ω.clear a
    exact ⟨z, hz, z • a, ha, h ▸ Matrix.ext fun i j => by simp [mul_apply, Finset.mul_sum, ← mul_assoc, ω.order.comm z hz (m i _)]⟩

namespace Model
variable {G : Given Φ T v D} (ω : Model G)

abbrev spot : Place Φ T := ⟨ω.w, ω.ε, ω.bounded, ω.pos, G.spans⟩

variable (G) in
def base : Model G := ⟨zero K, 1, bounded_zero Φ, one_pos, G.vol, G.isVolume, fun _ _ _ => rfl⟩

theorem eventually_int (x : Entry A s) : ∀ᶠ e in atTop, pi A s e * x ∈ leftOrder s Φ ω.w ω.ε :=
  (ω.spot.orders.bounded (mem_locals x)).mono fun _ h => ω.spot.orders.le h

def measure : Measure ω.spot.order where
  fn := ω.fn
  right m a h := by simpa only [Place.open_iff] using ω.is.right m a h
  tri a x b := by simpa only [Place.open_iff] using ω.is.tri a x b
  add a b := by simpa only [Place.open_iff] using ω.is.add a b
  perm {ι _ _} _ _ _ m e := by
    classical
    have := ω.is.left ((1 : Matrix ι ι (Entry A s)).submatrix e id) m (Fintype.card_congr e) fun i j => Def.one_mem (e i) j
    rw [show (1 : Matrix ι ι (Entry A s)).submatrix e id * m = m.submatrix e id from Matrix.ext (by simp [mul_apply, one_apply])] at this
    simpa only [Place.open_iff] using this
  shear {ι μ κ} _ _ _ m n b h h' := by
    classical
    rw [Place.open_iff] at h h'
    obtain ⟨e, he⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ω.eventually_int (b i j)).exists
    let d : ι ⊕ μ → ℝ := Sum.elim (fun _ => e) 0
    have k : fromBlocks (1 : Matrix ι ι (Entry A s)) (pi A s e • b) 0 (1 : Matrix μ μ (Entry A s)) * of (fun i k => pi A s (d i) * fromRows m n i k) =
        of fun i k => pi A s (d i) * fromRows (m + b * n) n i k :=
      Matrix.ext (by simp [d, mul_apply, one_apply, mul_add, Finset.mul_sum, mul_assoc])
    have := ω.is.left _ _ rfl (by simp [Def.one_mem, he]) (full_rows h d) (k ▸ full_rows h' d)
    rw [k, ω.is.rows d _ h, ω.is.rows d _ h'] at this; linarith

variable {X : AddSubgroup (ι → Univ (Entry A s))}

theorem vol_shift [DecidableEq ι] (hX : ω.spot.order.IsLat X) (e : ℝ)
    (h' : ω.spot.order.Thick (X.map (act (pi A s e • (1 : Matrix ι ι (Entry A s)))))) :
    ω.measure.vol (X.map (act (pi A s e • (1 : Matrix ι ι (Entry A s))))) = ω.measure.vol X - Fintype.card ι * e := by
  obtain ⟨μ, κ, _, _, p, t, h, rfl⟩ := hX.form
  rw [cut_map] at h' ⊢; rw [Measure.vol_cut _ h, Measure.vol_cut _ (GaussianFoundations.Cube.Space.Model.open_mul h h')]
  have := ω.is.rows (Sum.elim (fun _ => e) 0) _ (ω.spot.open_iff.1 h)
  rw [show of _ = fromRows (pi A s e • (1 : Matrix ι ι (Entry A s)) * p) t from Matrix.ext (by simp)] at this
  simp only [measure]; rw [this]; simp; ring

theorem vol_short {X : Place Φ T → AddSubgroup (ι → Univ (Entry A s))} (h : Def (Place.order) (shorts A s) X)
    (th : ∀ ω : Place Φ T, ω.order.Thick (X ω)) : ω.measure.vol (X ω.spot) = (base G).measure.vol (X (base G).spot) := by
  obtain ⟨μ, κ, _, _, p, t, hp, ht, h⟩ := h
  have k (ω : Model G) : ω.measure.vol (X ω.spot) = G.vol (fromRows p t) - G.vol t := by
    have o := open_rows.2 ⟨(h ω.spot).2 ▸ th ω.spot, (h ω.spot).1⟩
    rw [(h _).2, Measure.vol_cut _ o, ← ω.short _ (ω.spot.open_iff.1 o) (by simp [hp, ht]),
      ← ω.short _ (ω.spot.open_iff.1 (h _).1.open) ht]; rfl
  rw [k, k]

end Model
end Maass.HardSubspace₂.View
