import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.Fibre
open Filter Function Index

variable {I : Index} {S : I → System} {φ : Fibre I S}
  {R M M' M'' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M''] {n t : I → ℕ} {ν τ τ' a b : ℝ} {m : I → ℤ}
  {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {Y'' : ∀ i, (S i).Boxes R M''}
  {f f' : I → M →ₗ[R] M'} {g : I → M' →ₗ[R] M''} {v w : I → M} [Module.Finite R M] [Module.Finite R M']

namespace Bdd

theorem mono (h : φ.Bdd Y Y' f a) (le : a ≤ b) : φ.Bdd Y Y' f b :=
  fun n t t' hn l l' s => h n t t' hn l l' (s.mono (neg_le_neg le))

theorem of_null (h : I.Null R f) : φ.Bdd Y Y' f a :=
  fun _ _ _ hn _ _ _ => Mor.zero.of_eq ((h.res_map hn).mono fun _ => Eq.symm)

theorem zero : φ.Bdd Y Y' (fun _ => 0) a := of_null .zero

theorem add (h : φ.Bdd Y Y' f a) (k : φ.Bdd Y Y' f' a) : φ.Bdd Y Y' (fun i => f i + f' i) a :=
  fun n t t' hn l l' s => by simpa only [Res.map_add] using (h n t t' hn l l' s).add (k n t t' hn l l' s)

theorem neg (h : φ.Bdd Y Y' f a) : φ.Bdd Y Y' (fun i => -f i) a :=
  fun n t t' hn l l' s => by simpa only [Res.map_neg] using (h n t t' hn l l' s).neg

theorem sub (h : φ.Bdd Y Y' f a) (k : φ.Bdd Y Y' f' a) : φ.Bdd Y Y' (fun i => f i - f' i) a := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → I → M →ₗ[R] M'} (h : ∀ k ∈ s, φ.Bdd Y Y' (f k) a) :
    φ.Bdd Y Y' (fun i => ∑ k ∈ s, f k i) a :=
  fun n t t' hn l l' z => by simpa only [Res.map_sum] using Mor.finsetSum s fun k hk => h k hk n t t' hn l l' z

theorem cast (h : φ.Bdd Y Y' f a) (e : ∀ i x, f i x = f' i x) (le : a ≤ b) : φ.Bdd Y Y' f' b :=
  funext (fun i => LinearMap.ext (e i)) ▸ h.mono le

theorem congr_null (h : φ.Bdd Y Y' f a) (e : I.Null R fun i => f i - f' i) : φ.Bdd Y Y' f' a :=
  (h.sub (of_null e)).cast (by simp) le_rfl

theorem of_eq (h : φ.Bdd Y Y' f a) (e : ∀ᶠ i in I.𝒰, f i = f' i) : φ.Bdd Y Y' f' a :=
  h.congr_null (Null.zero.congr (e.mono fun _ e => by simp [e]))

end Bdd

namespace Vec

theorem mono (h : φ.Vec Y v a) (le : a ≤ b) : φ.Vec Y v b := Bdd.mono h le

theorem of_null (h : I.Null R v) : φ.Vec Y v a :=
  Bdd.of_null (.of_apply fun c => h.smul c)

theorem zero : φ.Vec Y (fun _ => 0) a := of_null .zero

theorem add (h : φ.Vec Y v a) (k : φ.Vec Y w a) : φ.Vec Y (fun i => v i + w i) a := (Bdd.add h k).cast (by simp) le_rfl

theorem neg (h : φ.Vec Y v a) : φ.Vec Y (fun i => -v i) a := (Bdd.neg h).cast (by simp) le_rfl

theorem sub (h : φ.Vec Y v a) (k : φ.Vec Y w a) : φ.Vec Y (fun i => v i - w i) a := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {v : ι → I → M} (h : ∀ k ∈ s, φ.Vec Y (v k) a) :
    φ.Vec Y (fun i => ∑ k ∈ s, v k i) a := (Bdd.sum h).cast (by simp [Finset.smul_sum]) le_rfl

theorem cast (h : φ.Vec Y v a) (e : ∀ i, v i = w i) (le : a ≤ b) : φ.Vec Y w b := funext e ▸ h.mono le

theorem congr_null (h : φ.Vec Y v a) (e : I.Null R fun i => v i - w i) : φ.Vec Y w a :=
  (h.sub (of_null e)).cast (by simp) le_rfl

theorem of_eq (h : φ.Vec Y v a) (e : ∀ᶠ i in I.𝒰, v i = w i) : φ.Vec Y w a :=
  Bdd.of_eq h (e.mono fun _ e => by rw [e])

end Vec

theorem IsLattice.bdd_id (h : φ.IsLattice Y) : φ.Bdd Y Y (fun _ => .id) 0 :=
  (h.smul (fun _ => 1) 0 (.const _)).cast (by simp) le_rfl

theorem IsLattice.state (h : φ.IsLattice Y) (hn : I.Modulus n) (le : t ≤ n) : φ.State fun i => Y i (n i) (t i) :=
  (h.box n t hn le).toState

def IsQuasiIntegralElement (φ : Fibre I S) (Y : ∀ i, (S i).Boxes R M) (x : I → M) (a : ℝ) : Prop :=
  φ.IsQuasiIntegralBounded (fun i => (S i).β R) Y (fun i => .toSpanSingleton R M (x i)) a

theorem qVec_iff : φ.IsQuasiIntegralElement Y v a ↔ ∃ m b, I.IntSize m b ∧ φ.Vec Y (fun i => m i • v i) (a + b) :=
  exists₂_congr fun m _ => and_congr_right fun _ =>
    ⟨fun h => h.cast (fun i c => smul_comm (m i) c (v i)) le_rfl, fun h => Bdd.cast h (fun i c => smul_comm c (m i) (v i)) le_rfl⟩

theorem Bdd.qBdd (h : φ.Bdd Y Y' f a) : φ.IsQuasiIntegralBounded Y Y' f a :=
  ⟨fun _ => 1, 0, intSize_const one_ne_zero, h.cast (by simp) (by simp)⟩

theorem IsQuasiIntegralBounded.cast (h : φ.IsQuasiIntegralBounded Y Y' f a) (e : ∀ i x, f i x = f' i x) (le : a ≤ b) : φ.IsQuasiIntegralBounded Y Y' f' b :=
  let ⟨m, c, s, h⟩ := h; ⟨m, c, s, h.cast (by simp [e]) (by simpa)⟩

theorem IsQuasiIntegralBounded.mono (h : φ.IsQuasiIntegralBounded Y Y' f a) (le : a ≤ b) : φ.IsQuasiIntegralBounded Y Y' f b := h.cast (fun _ _ => rfl) le

theorem IsQuasiIntegralBounded.neg (h : φ.IsQuasiIntegralBounded Y Y' f a) : φ.IsQuasiIntegralBounded Y Y' (fun i => -f i) a :=
  let ⟨m, c, s, h⟩ := h; ⟨m, c, s, h.neg.cast (by simp) le_rfl⟩

theorem IsQuasiIntegralBounded.congr_null (h : φ.IsQuasiIntegralBounded Y Y' f a) (e : I.Null R fun i => f i - f' i) : φ.IsQuasiIntegralBounded Y Y' f' a :=
  let ⟨m, c, s, h⟩ := h; ⟨m, c, s, h.congr_null ((e.zsmul m).of_eq fun _ => smul_sub ..)⟩

theorem IsQuasiIntegralBounded.of_zsmul (h : φ.IsQuasiIntegralBounded Y Y' (fun i => m i • f i) a) (s : I.IntSize m b) : φ.IsQuasiIntegralBounded Y Y' f (a - b) :=
  let ⟨_, _, s', h⟩ := h; ⟨_, _, s'.int_mul s, h.cast (by simp [mul_smul]) (by linarith)⟩

variable [StateTheory] [ElementFunctorNoiseTheory] [Module.Free R M] [Module.Free R M']
  [Module.Free R M''] [Module.Finite R M''] {x y : φ.Hat R M} {A B : AddSubgroup (φ.Hat R M)}

theorem smul_injective (s : I.IntSize m a) : Injective fun x : φ.Hat R M => m • x := fun x y e =>
  sub_eq_zero.1 (ElementFunctorNoiseTheory.eq_zero s (by rw [smul_sub]; exact sub_eq_zero.2 e))

theorem Bdd.mem (h : φ.Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (hx : x ∈ φ.ball Y τ) :
    φ.act f x ∈ φ.ball Y' (τ + a) := (ElementFunctorNoiseTheory.bdd_iff l l').1 h τ x hx

namespace IsLattice
variable (h : φ.IsLattice Y)
include h

theorem balls : φ.Balls Y := ElementFunctorNoiseTheory.balls h

theorem inside (τ : ℝ) : φ.Inside Y (φ.ball Y τ) := h.balls.inside τ

theorem mem_of_le (hx : x ∈ φ.ball Y τ) (le : τ ≤ τ') : x ∈ φ.ball Y τ' := h.balls.mono le hx

theorem eq_zero_of_nonpos (hx : x ∈ φ.ball Y τ) (le : τ ≤ 0) : x = 0 := (h.balls.nonpos le).le hx

theorem eq_zero (s : I.PowSize R n ν) (hx : x ∈ φ.ball Y τ) (le : τ ≤ ν) (z : φ.proj n x = 0) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := h.balls.div s hx z
  rw [h.eq_zero_of_nonpos hy (sub_nonpos.2 le), smul_zero]

theorem injOn (s : I.PowSize R n ν) (le : τ ≤ ν) : Set.InjOn (φ.proj n) (φ.ball Y τ : Set (φ.Hat R M)) :=
  fun _ a _ b e => sub_eq_zero.1 (h.eq_zero s (sub_mem a b) le (by rw [map_sub, e, sub_self]))

theorem smul_mem (s : I.SizeLE (fun i => m i) a) (hx : x ∈ φ.ball Y τ) : m • x ∈ φ.ball Y (τ + a) :=
  (h.smul m a s).mem h h hx

theorem exists_smul_eq (s : I.IntSize m 0) (hx : x ∈ φ.ball Y τ) : ∃ y ∈ φ.ball Y τ, m • y = x := by
  obtain ⟨y, hy, z, hz, rfl⟩ := h.balls.divide (τ := τ) (x := x) s (by simpa)
  exact ⟨z, hz, by rw [h.eq_zero_of_nonpos hy le_rfl, zero_add]⟩

theorem smul_mem_iff (s : I.IntSize m 0) : m • x ∈ φ.ball Y τ ↔ x ∈ φ.ball Y τ :=
  ⟨fun hx => let ⟨_, hy, e⟩ := h.exists_smul_eq s hx; smul_injective s e ▸ hy,
    fun hx => by simpa using h.smul_mem s.int_sizeLE hx⟩

theorem dim_N (hn : I.Modulus n) (le : t ≤ n) (s : I.PowSize R t τ) :
    dim (φ.N fun i => Y i (n i) (t i)) = Module.finrank R M * τ := by
  rw [(h.state hn le).dim_N, (h.box n t hn le).rk_id]
  exact Index.lim_eq (s.index_ker_down M le).tendsto

theorem inside_of_large (le : A ≤ φ.ball Y τ) (d : ∀ n ν, I.PowSize R n ν → τ' ≤ ν → Def (A.map (φ.proj n))) :
    φ.Inside Y A := by
  refine ⟨h, ⟨τ, le⟩, fun n hn => ?_⟩
  obtain ⟨ν, s⟩ := hn.exists_powSize R
  obtain ⟨k, sk⟩ := I.exists_powSize R (abs_nonneg τ')
  rw [← map_proj_down A (s.pow_add sk).modulus fun i => Nat.le_add_right ..]
  exact (d _ _ (s.pow_add sk) (by linarith [s.pow_nonneg, le_abs_self τ'])).map _

theorem inside_bot : φ.Inside Y ⊥ := ⟨h, ⟨0, bot_le⟩, by simp⟩

end IsLattice

namespace Inside
variable (p : φ.Inside Y A) (q : φ.Inside Y B)
include p

theorem eventually_le : ∀ᶠ τ in atTop, A ≤ φ.ball Y τ :=
  let ⟨τ, le⟩ := p.le; (eventually_ge_atTop τ).mono fun _ h => le.trans (p.lattice.balls.mono h)

private theorem dim_proj_le' (s : I.PowSize R n ν) (le : A ≤ φ.ball Y ν) (ht : I.Modulus t) :
    dim (A.map (φ.proj t)) ≤ dim (A.map (φ.proj n)) := by
  have hk := s.modulus.add ht
  have l : n ≤ fun i => n i + t i := fun i => Nat.le_add_right ..
  rw [← map_proj_down A hk l, ← map_proj_down A hk (n' := t) fun i => Nat.le_add_left ..]
  refine ((p.proj _ hk).dim_map_le _).trans (((p.proj _ hk).dim_map_eq_iff _).2 ?_).ge
  rintro _ ⟨x, hx, rfl⟩ z
  rw [down_proj hk l] at z
  rw [p.lattice.eq_zero s (le hx) le_rfl z, map_zero]

theorem dim_proj (s : I.PowSize R n ν) (le : A ≤ φ.ball Y ν) : dim (A.map (φ.proj n)) = φ.hdim A :=
  (IsGreatest.csSup_eq (s := .range fun t : {n // I.Modulus n} => dim (A.map (φ.proj t.1)))
    ⟨⟨⟨n, s.modulus⟩, rfl⟩, Set.forall_mem_range.2 fun t => p.dim_proj_le' s le t.2⟩).symm

omit p in
theorem _root_.ShtukaTheory.Index.exists_large (I : Index) (R : Type) [CommRing R] [Adic R] {P : ℝ → Prop} (h : ∀ᶠ ν in atTop, P ν) :
    ∃ n ν, I.PowSize R n ν ∧ P ν :=
  let ⟨ν, h, p⟩ := ((eventually_ge_atTop 0).and h).exists; let ⟨n, s⟩ := I.exists_powSize R h; ⟨n, ν, s, p⟩

theorem dim_proj_le (ht : I.Modulus t) : dim (A.map (φ.proj t)) ≤ φ.hdim A :=
  let ⟨_, _, s, le⟩ := I.exists_large R p.eventually_le; p.dim_proj s le ▸ p.dim_proj_le' s le ht

theorem zero_le_hdim : 0 ≤ φ.hdim A := (p.proj _ (.const 0)).dim_nonneg.trans (p.dim_proj_le (.const 0))

theorem map (l' : φ.IsLattice Y') (h : φ.Bdd Y Y' f a) : φ.Inside Y' (A.map (φ.act f)) :=
  let ⟨τ, le⟩ := p.le
  ⟨l', ⟨τ + a, AddSubgroup.map_le_iff_le_comap.2 fun _ hx => h.mem p.lattice l' (le hx)⟩,
    fun n hn => map_act_proj A f n ▸ (p.proj n hn).map _⟩

theorem proj_inf_comap {C : AddSubgroup (φ.Hat R M')} (l' : φ.IsLattice Y') (s : I.PowSize R n ν)
    (le : A.map (φ.act f) ≤ φ.ball Y' ν) (le' : C ≤ φ.ball Y' ν) : (A ⊓ C.comap (φ.act f)).map (φ.proj n) =
    A.map (φ.proj n) ⊓ (C.map (φ.proj n)).comap (φ.hom fun i => Res.map (n i) (f i)) := by
  have _ := p
  ext z; constructor
  · rintro ⟨x, ⟨a, c⟩, rfl⟩; exact ⟨⟨x, a, rfl⟩, _, c, proj_act ..⟩
  · rintro ⟨⟨x, a, rfl⟩, y, c, e⟩
    obtain rfl := l'.injOn s le_rfl (le' c) (le ⟨x, a, rfl⟩) (e.trans (proj_act ..).symm)
    exact ⟨x, ⟨a, c⟩, rfl⟩

theorem inf_comap {C : AddSubgroup (φ.Hat R M')} (r : φ.Inside Y' C) (h : φ.Bdd Y Y' f a) :
    φ.Inside Y (A ⊓ C.comap (φ.act f)) := by
  obtain ⟨τ, le⟩ := p.le
  obtain ⟨τ', k⟩ := eventually_atTop.1 ((p.map r.lattice h).eventually_le.and r.eventually_le)
  refine p.lattice.inside_of_large (τ' := τ') (inf_le_left.trans le) fun n ν s l => ?_
  rw [p.proj_inf_comap r.lattice s (k ν l).1 (k ν l).2]
  exact (p.proj n s.modulus).inf_comap (r.proj n s.modulus) _

theorem inf_ker (l' : φ.IsLattice Y') (h : φ.Bdd Y Y' f a) : φ.Inside Y (A ⊓ (φ.act f).ker) := p.inf_comap l'.inside_bot h

theorem hdim_map_add_hdim_inf_ker (l' : φ.IsLattice Y') (h : φ.Bdd Y Y' f a) :
    φ.hdim (A.map (φ.act f)) + φ.hdim (A ⊓ (φ.act f).ker) = φ.hdim A := by
  obtain ⟨n, ν, s, le, le'⟩ := I.exists_large R (p.eventually_le.and (p.map l' h).eventually_le)
  rw [← p.dim_proj s le, ← (p.map l' h).dim_proj s le', ← (p.inf_ker l' h).dim_proj s (inf_le_left.trans le), map_act_proj,
    ← AddMonoidHom.comap_bot, p.proj_inf_comap l' s le' bot_le, AddSubgroup.map_bot]
  exact (p.proj n s.modulus).dim_map _

theorem hdim_map_act_le (l' : φ.IsLattice Y') (h : φ.Bdd Y Y' f a) : φ.hdim (A.map (φ.act f)) ≤ φ.hdim A := by
  linarith [p.hdim_map_add_hdim_inf_ker l' h, (p.inf_ker l' h).zero_le_hdim]

omit p in
@[simp] theorem _root_.ShtukaTheory.Fibre.hdim_bot_eq_zero : φ.hdim (⊥ : AddSubgroup (φ.Hat R M)) = 0 := by simp [hdim]

theorem hdim_map_eq_of_injOn (l' : φ.IsLattice Y') (h : φ.Bdd Y Y' f a) (inj : ∀ x ∈ A, φ.act f x = 0 → x = 0) :
    φ.hdim (A.map (φ.act f)) = φ.hdim A := by
  rw [← p.hdim_map_add_hdim_inf_ker l' h, show A ⊓ (φ.act f).ker = ⊥ from le_bot_iff.1 fun x hx => inj x hx.1 hx.2, hdim_bot_eq_zero, add_zero]

omit p in
theorem _root_.ShtukaTheory.Fibre.map_proj_inf (hn : I.Modulus n) (le : t ≤ n) (C) : (A ⊓ .comap (φ.proj t) C).map (φ.proj n) =
    A.map (φ.proj n) ⊓ .comap (φ.hom fun i => Res.down R M (n i) (t i)) C := by
  ext z; constructor
  · rintro ⟨x, ⟨a, c⟩, rfl⟩; exact ⟨⟨x, a, rfl⟩, AddSubgroup.mem_comap.2 ((down_proj hn le x).symm ▸ c)⟩
  · rintro ⟨⟨x, a, rfl⟩, c⟩; exact ⟨x, ⟨a, AddSubgroup.mem_comap.2 (down_proj hn le x ▸ c)⟩, rfl⟩

theorem inf_proj (ht : I.Modulus t) {C} (c : Def C) : φ.Inside Y (A ⊓ .comap (φ.proj t) C) := by
  refine ⟨p.lattice, p.le.imp fun _ => inf_le_left.trans, fun n hn => ?_⟩
  rw [← map_proj_down _ (hn.add ht) (n' := n) fun i => Nat.le_add_right .., map_proj_inf (hn.add ht) fun i => Nat.le_add_left ..]
  exact ((p.proj _ (hn.add ht)).inf_comap c _).map _

theorem dim_proj_add (ht : I.Modulus t) : dim (A.map (φ.proj t)) + φ.hdim (A ⊓ (φ.proj t).ker) = φ.hdim A := by
  obtain ⟨n, ν, s, le⟩ := I.exists_large R p.eventually_le
  obtain ⟨τ, st⟩ := ht.exists_powSize R
  replace le := le.trans (p.lattice.balls.mono (le_add_of_nonneg_right st.pow_nonneg))
  replace s := s.pow_add st
  have l : t ≤ fun i => n i + t i := fun i => Nat.le_add_left ..
  rw [← p.dim_proj s le, ← AddMonoidHom.comap_bot, ← (p.inf_proj ht HasDim.def_bot).dim_proj s (inf_le_left.trans le),
    map_proj_inf s.modulus l, ← map_proj_down A s.modulus l]
  exact (p.proj _ s.modulus).dim_map _

include q

theorem sup : φ.Inside Y (A ⊔ B) :=
  ⟨p.lattice, (p.eventually_le.and q.eventually_le).exists.imp fun _ h => sup_le h.1 h.2,
    fun n hn => AddSubgroup.map_sup A B (φ.proj n) ▸ (p.proj n hn).sup (q.proj n hn)⟩

omit p q in
private theorem comap_id' : B.comap (φ.act fun _ => .id) = B := by ext; simp

theorem inf : φ.Inside Y (A ⊓ B) := comap_id' (B := B) ▸ p.inf_comap q p.lattice.bdd_id

theorem hatDimension_mono (le : A ≤ B) : φ.hdim A ≤ φ.hdim B := by
  obtain ⟨n, ν, s, l⟩ := I.exists_large R q.eventually_le
  rw [← p.dim_proj s (le.trans l), ← q.dim_proj s l]
  exact (p.proj n s.modulus).dim_mono (q.proj n s.modulus) (AddSubgroup.map_mono le)

theorem eq_of_le_of_hdim_le (le : A ≤ B) (h : φ.hdim B ≤ φ.hdim A) : A = B := by
  obtain ⟨n, ν, s, l⟩ := I.exists_large R q.eventually_le
  rw [← p.dim_proj s (le.trans l), ← q.dim_proj s l] at h
  refine le.antisymm fun x hx => ?_
  obtain ⟨y, hy, e⟩ := ((p.proj n s.modulus).eq_of_dim_le (q.proj n s.modulus) (AddSubgroup.map_mono le) h).ge ⟨x, hx, rfl⟩
  exact p.lattice.injOn s le_rfl (l (le hy)) (l hx) e ▸ hy

theorem modular : φ.hdim (A ⊔ B) + φ.hdim (A ⊓ B) = φ.hdim A + φ.hdim B := by
  obtain ⟨n, ν, s, l, l'⟩ := I.exists_large R (p.eventually_le.and q.eventually_le)
  rw [← p.dim_proj s l, ← q.dim_proj s l', ← (p.sup q).dim_proj s (sup_le l l'), ← (p.inf q).dim_proj s (inf_le_left.trans l),
    ← HasDim.modular (p.proj n s.modulus) (q.proj n s.modulus), AddSubgroup.map_sup]
  congr 2
  exact SetLike.coe_injective ((p.lattice.injOn s le_rfl).image_inter l l')

theorem hdim_sup_le_add : φ.hdim (A ⊔ B) ≤ φ.hdim A + φ.hdim B := by linarith [p.modular q, (p.inf q).zero_le_hdim]

omit q

theorem eq_bot (h : φ.hdim A ≤ 0) : A = ⊥ := (p.lattice.inside_bot.eq_of_le_of_hdim_le p bot_le (by simpa)).symm

theorem hdim_le_finrank_mul_of_le_range (f : I → M' →ₗ[R] M) (h0 : 0 ≤ τ) (le : A ≤ φ.ball Y τ) (r : A ≤ (φ.act f).range) :
    φ.hdim A ≤ Module.finrank R M' * τ := by
  obtain ⟨n, s⟩ := I.exists_powSize R h0
  rw [← p.dim_proj s le]
  refine le_trans ((p.proj n s.modulus).dim_mono ((p.lattice.state s.modulus le_rfl).def_N.inf_range _) ?_)
    (p.lattice.balls.dim_range f s.modulus le_rfl s)
  refine le_inf ((AddSubgroup.map_mono le).trans (p.lattice.balls.map_proj s.modulus le_rfl s).le) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, rfl⟩ := r hx
  exact ⟨_, (proj_act ..).symm⟩

end Inside

theorem IsLattice.inside_finsetSup (l : φ.IsLattice Y) {ι : Type*} {s : Finset ι} {A : ι → AddSubgroup (φ.Hat R M)}
    (h : ∀ k ∈ s, φ.Inside Y (A k)) : φ.Inside Y (s.sup A) ∧ φ.hdim (s.sup A) ≤ ∑ k ∈ s, φ.hdim (A k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using l.inside_bot
  | cons k s hk ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sum_cons]
    exact ⟨h.1.sup (ih h.2).1, by linarith [(ih h.2).2, h.1.hdim_sup_le_add (ih h.2).1]⟩

theorem Bdd.comp (k : φ.Bdd Y' Y'' g b) (h : φ.Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y')
    (l'' : φ.IsLattice Y'') : φ.Bdd Y Y'' (fun i => g i ∘ₗ f i) (a + b) :=
  (ElementFunctorNoiseTheory.bdd_iff l l'').2 fun τ x hx => by
    rw [← act_act, ← add_assoc]; exact k.mem l' l'' (h.mem l l' hx)

theorem Bdd.vec (h : φ.Bdd Y Y' f b) (hv : φ.Vec Y v a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') :
    φ.Vec Y' (fun i => f i (v i)) (a + b) := (h.comp hv (isLattice_β R) l l').cast (by simp) le_rfl

section
variable (l : φ.IsLattice Y) (l' : φ.IsLattice Y')
include l l'

theorem IsLattice.bdd_of_ball (pos : 0 < τ) (h : ∀ x ∈ φ.ball Y τ, φ.act f x ∈ φ.ball Y' (τ + a)) : φ.Bdd Y Y' f a := by
  refine (ElementFunctorNoiseTheory.bdd_iff l l').2 fun σ => ?_
  rcases le_total τ σ with le | le
  · refine l.balls.span (B := (φ.ball Y' (σ + a)).comap (φ.act f)) pos le fun m s x hx => ?_
    rw [AddSubgroup.mem_comap, act_smul]
    exact l'.mem_of_le (l'.smul_mem s (h x hx)) (by linarith)
  · intro x hx
    obtain ⟨e, s⟩ := I.exists_powSize R (sub_nonneg.2 le)
    refine l'.balls.cancel s.intSize_pow (h x (l.mem_of_le hx le)) ?_
    rw [← act_smul]
    exact l'.mem_of_le (h _ (l.mem_of_le (l.smul_mem s.intSize_pow.int_sizeLE hx) (by linarith))) (by linarith)

theorem IsLattice.exists_bdd_of_div (s : I.IntSize m b) (pos : 0 < τ)
    (h : ∀ x ∈ φ.ball Y τ, ∃ y ∈ φ.ball Y' (τ + a), φ.act f x = m • y) :
    ∃ (d : I → ℕ) (g : I → M →ₗ[R] M'), I.PowSize R d 0 ∧ φ.Bdd Y Y' g a ∧
      ∀ᶠ i in I.𝒰, (Adic.L R : ℤ) ^ d i • f i = m i • g i := by
  obtain ⟨e, ν, se, -, dv⟩ := s.exists_dvd_pow R
  obtain ⟨c, hc⟩ := I.skolem (α := fun _ => R) dv
  have key (x) (hx : x ∈ φ.ball Y τ) : φ.proj e (φ.act (fun i => c i • f i) x) = 0 := by
    obtain ⟨y, -, hy⟩ := h x hx
    rw [← proj_pow_smul e y, ← act_ext (f := fun i => (c i • .id) ∘ₗ f i) (f' := fun i => c i • f i) (by simp), ← act_act, hy,
      smul_def, act_act, smul_def, act_congr (hc.mono fun i h => ?_)]
    ext; simp [← Int.cast_smul_eq_zsmul R, h, mul_smul, smul_comm (c i)]
  obtain ⟨d, g, sd, hg⟩ := l.balls.denom (f := fun i => c i • f i) se fun x hx =>
    l.balls.span (B := ((φ.proj e).comp (φ.act fun i => c i • f i)).ker) pos (le_max_left τ ν) (fun k _ x hx => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, act_smul, smul_def, proj_act, key x hx, map_zero])
      (l.mem_of_le hx (le_max_right ..))
  have eq : ∀ᶠ i in I.𝒰, (Adic.L R : ℤ) ^ d i • f i = m i • g i := hc.mono fun i h =>
    LinearMap.ext fun x => Adic.pow_smul_injective R (e i) <| by
      have := congr((m i : R) • $(hg i) x)
      simp only [← Int.cast_smul_eq_zsmul R, LinearMap.smul_apply, Int.cast_pow, Int.cast_natCast, h] at this ⊢
      linear_combination (norm := module) this
  refine ⟨d, g, sd, l.bdd_of_ball l' pos fun x hx => ?_, eq⟩
  obtain ⟨y, hy, e⟩ := h x hx
  have := congr($(act_congr (φ := φ) eq) x)
  rw [act_zsmul, act_zsmul, e, smul_comm] at this
  exact smul_injective s this ▸ (l'.smul_mem_iff sd.intSize_pow).2 hy

end

namespace Bdd

theorem zsmul (h : φ.Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (s : I.SizeLE (fun i => m i) b) :
    φ.Bdd Y Y' (fun i => m i • f i) (a + b) := (l'.smul m b s).comp h l l' l'

theorem of_zsmul (h : φ.Bdd Y Y' (fun i => m i • f i) a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (s : I.IntSize m 0) :
    φ.Bdd Y Y' f a :=
  (ElementFunctorNoiseTheory.bdd_iff l l').2 fun _ x hx => (l'.smul_mem_iff s).1 (act_zsmul m f x ▸ h.mem l l' hx)

theorem cancel {c : ℝ} (h : φ.Bdd Y Y' (fun i => m i • f i) a) (k : φ.Bdd Y Y' f c) (l : φ.IsLattice Y)
    (l' : φ.IsLattice Y') (s : I.IntSize m b) : φ.Bdd Y Y' f (a - b) :=
  (ElementFunctorNoiseTheory.bdd_iff l l').2 fun _ x hx => l'.balls.cancel s (k.mem l l' hx)
    (l'.mem_of_le (act_zsmul m f x ▸ h.mem l l' hx) (by linarith))

theorem of_pow_smul (h : φ.Bdd Y Y' (fun i => (Adic.L R : ℤ) ^ n i • f i) a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y')
    (s : I.PowSize R n ν) : φ.Bdd Y Y' f (a - ν) :=
  (ElementFunctorNoiseTheory.bdd_iff l l').2 fun τ x hx => by
    have := h.mem l l' hx
    rw [act_zsmul] at this
    obtain ⟨y, hy, e⟩ := l'.balls.div s this (proj_pow_smul ..)
    exact l'.mem_of_le (smul_injective s.intSize_pow e ▸ hy) (by linarith)

theorem null (h : φ.Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (neg : a < 0) : I.Null R f :=
  l.balls.null (neg_pos.2 neg) fun _ hx => l'.eq_zero_of_nonpos (h.mem l l' hx) (by simp)

theorem null_of_mem (h : φ.Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (s : I.PowSize R n ν) (lt : a < ν)
    (z : ∀ᶠ i in I.𝒰, Res.map (n i) (f i) = 0) : I.Null R f :=
  l.balls.null (sub_pos.2 lt) fun _ hx => l'.eq_zero s (h.mem l l' hx) (by simp) (by rw [proj_act, hom_eq_zero z])

theorem of_forall_gt (h : ∀ b > a, φ.Bdd Y Y' f b) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') : φ.Bdd Y Y' f a :=
  (ElementFunctorNoiseTheory.bdd_iff l l').2 fun τ x hx => l'.balls.le_of_forall ((l.inside τ).map l' (h _ (lt_add_one a)))
    (fun ε pos => AddSubgroup.map_le_iff_le_comap.2 fun _ hy =>
      add_assoc τ a ε ▸ (h (a + ε) (by linarith)).mem l l' hy) ⟨x, hx, rfl⟩

theorem exists_least (h : φ.Bdd Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (ne : ¬ I.Null R f) :
    ∃ c ≥ 0, ∀ b, φ.Bdd Y Y' f b ↔ c ≤ b := by
  have lo (b) (k : φ.Bdd Y Y' f b) : 0 ≤ b := not_lt.1 fun lt => ne (k.null l l' lt)
  refine ⟨sInf {b | φ.Bdd Y Y' f b}, le_csInf ⟨a, h⟩ lo, fun b => ⟨fun k => csInf_le ⟨0, lo⟩ k, mono ?_⟩⟩
  exact of_forall_gt (fun b lt => let ⟨_, k, lt⟩ := exists_lt_of_csInf_lt ⟨a, h⟩ lt; mono k lt.le) l l'

end Bdd

namespace Vec

theorem zsmul (h : φ.Vec Y v a) (l : φ.IsLattice Y) (s : I.SizeLE (fun i => m i) b) : φ.Vec Y (fun i => m i • v i) (a + b) :=
  (l.smul m b s).vec h l l

private theorem pull (h : φ.Vec Y (fun i => m i • v i) a) :
    φ.Bdd (fun i => (S i).β R) Y (fun i => m i • .toSpanSingleton R M (v i)) a :=
  Bdd.cast h (fun i c => smul_comm c (m i) (v i)) le_rfl

theorem of_zsmul (h : φ.Vec Y (fun i => m i • v i) a) (l : φ.IsLattice Y) (s : I.IntSize m 0) : φ.Vec Y v a :=
  h.pull.of_zsmul (isLattice_β R) l s

theorem cancel {c : ℝ} (h : φ.Vec Y (fun i => m i • v i) a) (k : φ.Vec Y v c) (l : φ.IsLattice Y) (s : I.IntSize m b) :
    φ.Vec Y v (a - b) := h.pull.cancel k (isLattice_β R) l s

theorem of_pow_smul (h : φ.Vec Y (fun i => (Adic.L R : ℤ) ^ n i • v i) a) (l : φ.IsLattice Y) (s : I.PowSize R n ν) :
    φ.Vec Y v (a - ν) := h.pull.of_pow_smul (isLattice_β R) l s

theorem null (h : φ.Vec Y v a) (l : φ.IsLattice Y) (neg : a < 0) : I.Null R v := by
  simpa using (Bdd.null h (isLattice_β R) l neg).apply fun _ => 1

theorem null_of_mem (h : φ.Vec Y v a) (l : φ.IsLattice Y) (s : I.PowSize R n ν) (lt : a < ν)
    (z : ∀ᶠ i in I.𝒰, v i ∈ mults R M (n i)) : I.Null R v := by
  simpa using (Bdd.null_of_mem h (isLattice_β R) l s lt
    (z.mono fun _ z => Res.map_eq_zero.2 fun c => Submodule.smul_mem _ c z)).apply fun _ => 1

theorem of_forall_gt (h : ∀ b > a, φ.Vec Y v b) (l : φ.IsLattice Y) : φ.Vec Y v a := Bdd.of_forall_gt h (isLattice_β R) l

theorem exists_least (h : φ.Vec Y v a) (l : φ.IsLattice Y) (ne : ¬ I.Null R v) : ∃ c ≥ 0, ∀ b, φ.Vec Y v b ↔ c ≤ b :=
  Bdd.exists_least h (isLattice_β R) l fun z => ne (by simpa using z.apply fun _ => 1)

end Vec

theorem vec_intCast (s : I.SizeLE (fun i => m i) a) : φ.Vec (fun i => (S i).β R) (fun i => (m i : R)) a :=
  ((isLattice_β R).smul m a s).cast (by simp [mul_comm]) le_rfl

theorem vec_β_iff {x : I → R} : φ.Vec (fun i => (S i).β R) x a ↔
    ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.IntSize d 0 ∧ I.SizeLE (fun i => u i) a ∧ I.Null R fun i => (d i : R) * x i - u i :=
  ⟨ElementFunctorNoiseTheory.fraction, fun ⟨_, _, _, sd, su, z⟩ =>
    Vec.of_zsmul ((vec_intCast su).congr_null (z.neg.of_eq (by simp))) (isLattice_β R) sd⟩

namespace IsQuasiIntegralBounded

theorem bdd (h : φ.IsQuasiIntegralBounded Y Y' f a) (k : φ.Bdd Y Y' f b) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') : φ.Bdd Y Y' f a :=
  let ⟨_, _, s, h⟩ := h; (h.cancel k l l' s).mono (by simp)

theorem zsmul (h : φ.IsQuasiIntegralBounded Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (s : I.SizeLE (fun i => m i) b) :
    φ.IsQuasiIntegralBounded Y Y' (fun i => m i • f i) (a + b) :=
  let ⟨k, c, s', h⟩ := h; ⟨k, c, s', (h.zsmul l l' s).cast (fun i x => smul_comm (m i) (k i) (f i x)) (by linarith)⟩

theorem add (h : φ.IsQuasiIntegralBounded Y Y' f a) (k : φ.IsQuasiIntegralBounded Y Y' f' a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') :
    φ.IsQuasiIntegralBounded Y Y' (fun i => f i + f' i) a := by
  obtain ⟨m, b, s, h⟩ := h
  obtain ⟨m', b', s', k⟩ := k
  exact ⟨_, _, s.int_mul s', ((h.zsmul l l' s'.int_sizeLE).add ((k.zsmul l l' s.int_sizeLE).mono (by linarith))).cast
    (fun i x => by simp [mul_smul, smul_comm (m i)]) (by linarith)⟩

theorem sub (h : φ.IsQuasiIntegralBounded Y Y' f a) (k : φ.IsQuasiIntegralBounded Y Y' f' a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') :
    φ.IsQuasiIntegralBounded Y Y' (fun i => f i - f' i) a := by simpa only [sub_eq_add_neg] using h.add k.neg l l'

theorem sum {ι : Type*} {s : Finset ι} {f : ι → I → M →ₗ[R] M'} (h : ∀ k ∈ s, φ.IsQuasiIntegralBounded Y Y' (f k) a) (l : φ.IsLattice Y)
    (l' : φ.IsLattice Y') : φ.IsQuasiIntegralBounded Y Y' (fun i => ∑ k ∈ s, f k i) a := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction f (φ.IsQuasiIntegralBounded Y Y' · a) (fun _ _ p q => p.add q l l') Bdd.zero.qBdd h

theorem comp (k : φ.IsQuasiIntegralBounded Y' Y'' g b) (h : φ.IsQuasiIntegralBounded Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y')
    (l'' : φ.IsLattice Y'') : φ.IsQuasiIntegralBounded Y Y'' (fun i => g i ∘ₗ f i) (a + b) := by
  obtain ⟨m, c, s, h⟩ := h
  obtain ⟨m', c', s', k⟩ := k
  exact ⟨_, _, s.int_mul s', (k.comp h l l' l'').cast (fun i x => by simp [mul_smul, smul_comm (m i)]) (by linarith)⟩

theorem vec (h : φ.IsQuasiIntegralBounded Y Y' f b) (hv : φ.IsQuasiIntegralElement Y v a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') :
    φ.IsQuasiIntegralElement Y' (fun i => f i (v i)) (a + b) := (h.comp hv (isLattice_β R) l l').cast (by simp) le_rfl

theorem of_forall_gt (h : ∀ b > a, φ.IsQuasiIntegralBounded Y Y' f b) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') : φ.IsQuasiIntegralBounded Y Y' f a := by
  obtain ⟨m, c, s, k⟩ := h _ (lt_add_one a)
  exact ⟨m, c, s, Bdd.of_forall_gt (fun b lt =>
    (((h (b - c) (by linarith)).zsmul l l' s.int_sizeLE).bdd k l l').mono (by simp)) l l'⟩

theorem exists_least (h : φ.IsQuasiIntegralBounded Y Y' f a) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (ne : ¬ I.Null R f) :
    ∃ c, ∀ b, φ.IsQuasiIntegralBounded Y Y' f b ↔ c ≤ b := by
  obtain ⟨m, d, s, k⟩ := h
  obtain ⟨c, -, e⟩ := k.exists_least l l' fun z => ne (z.of_zsmul s)
  exact ⟨c - d, fun b => ⟨fun h => by linarith [(e _).1 ((h.zsmul l l' s.int_sizeLE).bdd k l l')],
    fun le => ⟨m, d, s, (e _).2 (by linarith)⟩⟩⟩

theorem closed (h : φ.IsQuasiIntegralBounded Y Y' f a) (l' : φ.IsLattice Y') : φ.Closed Y f :=
  let ⟨m, b, s, h⟩ := h
  ⟨M', _, _, ‹_›, ‹_›, Y', _, _, l', h, ⟨fun i => m i • .id, Null.zero.of_eq fun _ => by ext; simp⟩,
    fun _ => .id, m, b, s, Null.zero.of_eq (by simp)⟩

end IsQuasiIntegralBounded

theorem Inside.inf_closed (p : φ.Inside Y A) (c : φ.Closed Y f) : φ.Inside Y (A ⊓ (φ.act f).ker) := by
  obtain ⟨P, _, _, _, _, Z, g, a, l, hg, ⟨h, e⟩, h', m, b, s, e'⟩ := c
  convert p.inf_ker l hg using 2
  ext x
  simp only [AddMonoidHom.mem_ker]
  refine ⟨fun z => by rw [act_congr_null e, ← act_act, z, map_zero], fun z => ElementFunctorNoiseTheory.eq_zero s ?_⟩
  rw [← act_zsmul, act_congr_null e', ← act_act, z, map_zero]

end ShtukaTheory.Fibre
