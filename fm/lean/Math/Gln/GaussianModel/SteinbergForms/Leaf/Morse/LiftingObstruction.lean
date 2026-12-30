import Gln.GaussianModel.SteinbergForms.Leaf.Morse.CohomologyGrowth
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces
import Mathlib.Analysis.Normed.Field.Ultra
namespace SteinbergForms.Leaf.Morse
open RamanujanBound RamanujanBound.Variety CategoryTheory Function
noncomputable section

variable {k K P : Type} [CommRing k] [NormedField K] [IsUltrametricDist K] {X : Variety k}

theorem exists_mod {W : Type} [AddCommGroup W] [Module X.A W] (V : X.G → AddSubgroup W) (h : ∀ (t : X.Form) d, ∀ w ∈ V d, t.val • w ∈ V (t.deg + d))
    (s : W →ₗ[X.A] W) (u : X.G) (hs : ∀ d, ∀ w ∈ V d, s w ∈ V (d + u)) :
    ∃ (M : X.Mod) (v : M →ₗ[X.A] W) (φ : M ⟶ M.twist u), (∀ d, Set.BijOn v (M.deg d) (V d)) ∧ ∀ m, v (φ m) = s (v m) := by
  let _ := Module.compHom W (algebraMap k X.A)
  have : IsScalarTower k X.A W := .of_algebraMap_smul fun _ _ => rfl
  let S (d) : Submodule k W := ⟨(V d).toAddSubmonoid, fun c w m => zero_add d ▸ h ⟨0, _, SetLike.algebraMap_mem_graded _ c⟩ d w m⟩
  let T : X.Parts (S ·) :=
    { act e := .mk₂ k (fun a w => ⟨a.1 • w.1, e ▸ h ⟨_, _, a.2⟩ _ _ w.2⟩) (fun _ _ _ => Subtype.ext (add_smul ..)) (fun c a w => Subtype.ext (smul_assoc c a.1 w.1))
        (fun _ _ _ => Subtype.ext (smul_add ..)) fun c a w => Subtype.ext (smul_comm a.1 c w.1)
      one_act _ := Subtype.ext (one_smul ..)
      mul_act _ _ _ _ _ := Subtype.ext (mul_smul ..) }
  let v : T.Total →+ W := DirectSum.toAddMonoid fun d => (S d).subtype.toAddMonoidHom
  have e (d w) : v (T.of d w) = w.1 := DirectSum.toAddMonoid_of ..
  refine ⟨.ofParts T, (Mod.ofParts T).linearOf (.id _) v ?_, T.desc _ (fun d => (T.of (d + u) ∘ₗ (s.restrictScalars k).restrict (hs d)).toAddMonoidHom)
    (fun _ _ => T.of_mem _) fun g d a w => ?_, fun d => ⟨?_, ?_, fun w m => ⟨_, T.of_mem ⟨w, m⟩, e ..⟩⟩, T.induction (fun d w => ?_) (by simp +contextual)⟩
  · rintro g d a m _ ⟨w, rfl⟩; rw [T.smul_of rfl m, e, e]; rfl
  · exact (congrArg (T.of _) (Subtype.ext (s.map_smul a.1 w.1))).trans (T.smul_of (add_assoc g d u).symm a.2 ⟨s w, hs d w w.2⟩).symm
  · rintro _ ⟨w, rfl⟩; exact (e d w).symm.subst (motive := (· ∈ V d)) w.2
  · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ q; exact congrArg _ (Subtype.ext ((e d w).symm.trans (q.trans (e d w'))))
  · exact (congrArg v (T.desc_of ..)).trans ((e ..).trans (congrArg s (e d w).symm))

variable (X K P) in
structure Layer where
  ev : X.A →+* P → K
  le (a z) : ‖ev a z‖₊ ≤ 1
  F : X.G → AddSubgroup (P → K)
  mul_mem {a b f g} : f ∈ F a → g ∈ F b → f * g ∈ F (a + b)
  ev_mem (t : X.Form) : ev t.val ∈ F t.deg
  charts : Set (Submonoid X.Form)
  cover (x : X.Point) : ∃ U ∈ charts, ∀ t ∈ U, t.val ∉ x.ideal
  irr : ∀ U ∈ charts, ∃ t ∈ U, t.val ∈ X.irr
  unit (z) : ∃ U ∈ charts, ∀ t ∈ U, ‖ev t.val z‖₊ = 1

namespace Layer
variable (L : Layer K P X) {f g s : P → K} {a b d u : X.G}

def B (_ : Layer K P X) := P → K
instance : CommRing L.B := inferInstanceAs (CommRing (P → K))
instance : Module X.A L.B := .compHom L.B (show X.A →+* L.B from L.ev)

def small : Submodule X.A L.B where
  carrier := {f : P → K | ∀ z, ‖f z‖₊ ≤ 1}
  add_mem' a b z := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (a z) (b z))
  zero_mem' _ := nnnorm_zero.trans_le zero_le_one
  smul_mem' a _ h z := (nnnorm_mul ..).trans_le (mul_le_one' (L.le a z) (h z))

abbrev W := L.B ⧸ L.small

def cls : (P → K) →+ L.W := L.small.mkQ.toAddMonoidHom

theorem cls_surjective : Surjective L.cls := L.small.mkQ_surjective
theorem smul_cls (a : X.A) : a • L.cls f = L.cls (L.ev a * f) := rfl
theorem cls_eq_zero : L.cls f = 0 ↔ ∀ z, ‖f z‖₊ ≤ 1 := Submodule.Quotient.mk_eq_zero L.small
theorem cls_eq : L.cls f = L.cls g ↔ ∀ z, ‖f z - g z‖₊ ≤ 1 := Submodule.Quotient.eq L.small

theorem exists_mul (h : ∀ z, ‖s z‖₊ ≤ 1) : ∃ S : L.W →ₗ[X.A] L.W, ∀ f, S (L.cls f) = L.cls (s * f) :=
  ⟨L.small.mapQ _ ⟨⟨fun f : P → K => s * f, mul_add s⟩, fun a f => mul_left_comm s (L.ev a) f⟩
    fun _ m z => (nnnorm_mul ..).trans_le (mul_le_one' (h z) (m z)), fun _ => rfl⟩

theorem sep {w : L.W} (h : ∀ U ∈ L.charts, ∃ t ∈ U, t.val • w = 0) : w = 0 := by
  obtain ⟨f, rfl⟩ := L.cls_surjective w
  refine L.cls_eq_zero.2 fun z => ?_
  obtain ⟨U, m, o⟩ := L.unit z
  obtain ⟨t, i, e⟩ := h U m
  simpa [o t i] using L.cls_eq_zero.1 ((L.smul_cls _).symm.trans e) z

theorem glue {t : L.charts → X.Form} (m : ∀ U, t U ∈ U.1) {w : L.charts → L.W} (h : ∀ i j, (t i).val • w j = (t j).val • w i) : ∃ b, ∀ i, (t i).val • b = w i := by
  obtain ⟨f, rfl⟩ := L.cls_surjective.comp_left w
  choose U i o using L.unit
  refine ⟨L.cls fun z => f ⟨_, i z⟩ z / L.ev (t ⟨_, i z⟩).val z, fun j => (L.smul_cls _).trans (L.cls_eq.2 fun z => ?_)⟩
  have n := o z _ (m ⟨_, i z⟩)
  have : L.ev (t ⟨_, i z⟩).val z ≠ 0 := fun e => by simp [e] at n
  simp only [comp_apply, smul_cls, cls_eq] at h
  rw [← mul_one ‖_‖₊]; nth_rw 1 [← n]; rw [← nnnorm_mul]
  convert h j ⟨_, i z⟩ z using 2; simp only [Pi.mul_apply]; field_simp

omit [IsUltrametricDist K] in
theorem mul_mem' (h : f ∈ L.F a) (k : g ∈ L.F b) (e : a + b = d := by (try simp only [Form.deg_mul]); abel) : f * g ∈ L.F d := e ▸ L.mul_mem h k

def loc (d : X.G) : AddSubgroup L.W where
  carrier := {w | ∀ U ∈ L.charts, ∃ t ∈ U, ∃ g ∈ L.F (t.deg + d), t.val • w = L.cls g}
  zero_mem' _ _ := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  neg_mem' h U m := let ⟨t, i, g, j, e⟩ := h U m; ⟨t, i, -g, neg_mem j, by simpa⟩
  add_mem' h k U m := by
    obtain ⟨s, hs, f, hf, e⟩ := h U m; obtain ⟨t, ht, g, hg, q⟩ := k U m
    refine ⟨s * t, U.mul_mem hs ht, _, add_mem (L.mul_mem' (L.ev_mem t) hf) (L.mul_mem' (L.ev_mem s) hg), ?_⟩
    rw [map_add, ← smul_cls, ← smul_cls, ← e, ← q, Form.val_mul]; module

theorem exists_section {M : X.Mod} {v : M →ₗ[X.A] L.W} (bij : ∀ d, Set.BijOn v (M.deg d) (L.loc d)) {c} (h : c ∈ (M.H 0).deg d) :
    ∃ m ∈ M.deg d, X.toH M m = c := by
  have (U : L.charts) : ∃ t ∈ U.1, ∃ m ∈ M.deg (t.deg + d), X.toH M m = t.val • c := by
    obtain ⟨t, i, r⟩ := L.irr U U.2
    obtain ⟨n, m, j, e⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (Ideal.le_radical r) h
    exact ⟨t ^ n, U.1.pow_mem i n, m, M.mem_of_eq j (add_comm ..), e⟩
  choose t ht m hm e using this
  obtain ⟨b, q⟩ := L.glue ht (w := fun U => v (m U)) fun i j => sub_eq_zero.1 <| L.sep fun U c => by
    obtain ⟨s, hs, r⟩ := L.irr U c
    obtain ⟨n, z⟩ := toH_eq_zero.1 (show X.toH M ((t i).val • m j - (t j).val • m i) = 0 by simp only [map_sub, map_smul, e]; module) _ r
    exact ⟨s ^ n, U.pow_mem hs n, by simpa using congrArg v z⟩
  obtain ⟨b, hb, rfl⟩ := (bij d).surjOn (a := b) fun U c => by
    obtain ⟨s, hs, g, hg, e⟩ := (bij _).mapsTo (hm ⟨U, c⟩) U c
    exact ⟨s * t ⟨U, c⟩, U.mul_mem hs (ht ⟨U, c⟩), g, by rwa [Form.deg_mul, add_assoc], by rwa [Form.val_mul, mul_smul, q]⟩
  refine ⟨b, hb, sub_eq_zero.1 ((X.torsion_H M).le (mem_torsion_iff_forms.2 fun x => ?_))⟩
  obtain ⟨U, i, n⟩ := L.cover x
  refine ⟨_, n _ (ht ⟨U, i⟩), ?_⟩
  rw [smul_sub, ← e, ← map_smul, (bij _).injOn (M.smul_mem (t ⟨U, i⟩).mem hb) (hm _) (by rw [map_smul, q]), sub_self]

structure Divisor (u : X.G) (s : P → K) : Prop where
  le (z) : ‖s z‖₊ ≤ 1
  ne (z) : s z ≠ 0
  mem : s ∈ L.F u
  inv_mem : s⁻¹ ∈ L.F (-u)
  finite : ∃ c ∈ L.F 0, ∀ d, ∀ f ∈ L.F d, (∀ z, ‖s z * f z‖₊ ≤ 1) → ∀ U ∈ L.charts, ∃ t ∈ U, ∃ a ∈ X.deg (t.deg + d), t.val • L.cls f = a • L.cls c

def zeros (s : P → K) : Set X.Point := {x | ∀ t : X.Form, (∀ z, ‖L.ev t.val z‖₊ ≤ ‖s z‖₊) → t.val ∈ x.ideal}

def Lifts (s : P → K) (a b : X.G) (N : ℕ∞) : Prop :=
  ∃ (T : Type) (t : T → L.W), ENat.card T ≤ N ∧ ∀ w ∈ L.loc b, ∃ i f, L.cls f ∈ L.loc a ∧ w = t i + L.cls (s * f)

variable {L} [IsNoetherianRing X.A]

theorem Divisor.exists_step (D : L.Divisor u s) : ∃ Q : X.Mod, X.Coherent Q ∧ X.supp Q ⊆ L.zeros s ∧ ∀ d, L.Lifts s d (d + u) (size 1 Q d) := by
  obtain ⟨S, hS⟩ := L.exists_mul D.le
  have glob {d f} (h : f ∈ L.F d) : L.cls f ∈ L.loc d := fun U _ => ⟨1, U.one_mem, f, by simpa, by simp⟩
  obtain ⟨M, v, φ, bij, hφ⟩ := exists_mod L.loc
    (fun r d w h U c => let ⟨t, i, g, j, e⟩ := h U c; ⟨t, i, _, L.mul_mem' (L.ev_mem r) j, by rw [smul_comm, e]; rfl⟩) S u
    fun d w h U c => let ⟨t, i, g, j, e⟩ := h U c; ⟨t, i, _, L.mul_mem' D.mem j, by rw [← map_smul, e, hS]⟩
  have ker (m : Mod.ker φ) : S (v m.1) = 0 := by rw [← hφ, show φ m.1 = 0 from m.2, map_zero]
  refine ⟨Mod.ker φ, ?_, fun x h t l => by_contra fun n => (Mod.ker φ).notMem_supp_of_deg (fun d m i => ⟨_, n, Subtype.ext ?_⟩) h, fun d => ?_⟩
  · obtain ⟨c, hc, fin⟩ := D.finite
    obtain ⟨b, hb, e⟩ := (bij 0).surjOn (glob hc)
    have := M.homog_span (s := {b}) fun _ h => ⟨0, h ▸ hb⟩
    let N := (Submodule.span X.A {b}).comap (M.incl φ.hom.ker).hom
    refine ⟨N, Submodule.fg_of_fg_map_injective φ.hom.ker.subtype Subtype.val_injective ((Submodule.fg_span_singleton b).of_le (Submodule.map_comap_le ..)),
      (Mod.null_iff ((Mod.ker φ).quot N)).2 (Set.eq_empty_of_forall_notMem fun x => Mod.notMem_supp_of_deg _ ?_)⟩
    rintro d _ ⟨m, hm, rfl⟩
    obtain ⟨U, i, n⟩ := L.cover x
    obtain ⟨t, ht, g, hg, q⟩ := (bij d).mapsTo (x := m.1) hm U i
    obtain ⟨r, hr, a, ha, z⟩ := fin _ g hg ((L.cls_eq_zero (f := s * g)).1 (by rw [← hS, ← q, map_smul, ker, smul_zero])) U i
    refine ⟨_, n _ (U.mul_mem hr ht), (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton.2 ⟨a, ?_⟩)⟩
    exact (bij _).injOn (M.smul_mem ha hb) (M.smul_mem' (m := m.1) (r * t).mem hm (by simp [add_assoc])) 
      (show v (a • b) = v ((r * t).val • m.1) by simp only [map_smul, Form.val_mul, mul_smul, q, z, e])
  · refine (bij _).injOn (M.smul_mem (m := m.1) t.mem i) (zero_mem _) ?_
    obtain ⟨f, e⟩ := L.cls_surjective (v m.1)
    have := ker m
    rw [← e, hS, cls_eq_zero] at this
    rw [map_smul, ZeroMemClass.coe_zero, map_zero, ← e, smul_cls, cls_eq_zero]
    exact fun z => le_trans (by simp only [Pi.mul_apply, nnnorm_mul]; grw [l z]) (this z)
  have E : X.ShortExact (M.incl φ.hom.ker).hom φ.hom := .ker <| (Mod.null_iff (Mod.coker φ)).2 <| Set.eq_empty_of_forall_notMem fun x =>
    Mod.notMem_supp_of_deg _ <| by
      rintro d _ ⟨m, hm, rfl⟩
      obtain ⟨U, i, n⟩ := L.cover x
      obtain ⟨t, ht, g, hg, q⟩ := (bij _).mapsTo hm U i
      obtain ⟨b, hb, e⟩ := (bij (t.deg + d)).surjOn (glob (L.mul_mem' D.inv_mem hg))
      refine ⟨_, n t ht, (Submodule.Quotient.mk_eq_zero _).2 ⟨b, (bij _).injOn (φ.map_mem hb) ((M.twist u).smul_mem t.mem hm) ?_⟩⟩
      rw [hφ, e, hS, map_smul, q]; exact congrArg _ (funext fun z => mul_inv_cancel_left₀ (D.ne z) _)
  let ob := ((M.twist u).toH ≫ E.delta 0).part d
  refine ⟨_, fun c => v (invFun ob c).1, le_rfl, fun w h => ?_⟩
  obtain ⟨m, hm, rfl⟩ := (bij _).surjOn h
  have z : ob (⟨m, hm⟩ - invFun ob (ob ⟨m, hm⟩)) = 0 := by rw [map_sub, invFun_eq (f := ob) ⟨_, rfl⟩, sub_self]
  obtain ⟨c, hc, e⟩ := E.exists₃ ((M.twist u).toH.map_mem (sub_mem hm (invFun ob (ob ⟨m, hm⟩)).2)) (congrArg Subtype.val z)
  obtain ⟨b, hb, rfl⟩ := L.exists_section bij hc
  obtain ⟨f, q⟩ := L.cls_surjective (v b)
  refine ⟨ob ⟨m, hm⟩, f, q ▸ (bij d).mapsTo hb, sub_eq_zero.1 (L.sep fun U i => ?_)⟩
  obtain ⟨t, ht, r⟩ := L.irr U i
  obtain ⟨n, z⟩ := toH_eq_zero.1 (show X.toH M (m - (invFun ob (ob ⟨m, hm⟩)).1 - φ b) = 0 from (map_sub ..).trans (sub_eq_zero.2 e.symm)) _ r
  exact ⟨t ^ n, U.pow_mem ht n, by simpa [← hS, q, hφ, sub_sub] using congrArg v z⟩

theorem Divisor.exists_sheaf (D : L.Divisor u s) : ∃ Q : X.Mod, X.Coherent Q ∧ X.supp Q ⊆ L.zeros s ∧
    ∀ d N C, (∀ j < N, size 1 Q (d + j • u) ≤ C) → L.Lifts (s ^ N) d (d + N • u) (C ^ N) := by
  obtain ⟨Q, c, z, h⟩ := D.exists_step
  obtain ⟨S, hS⟩ := L.exists_mul D.le
  refine ⟨Q, c, z, fun d (N : ℕ) C l => ?_⟩
  induction N with
  | zero => exact ⟨Unit, 0, by simp, L.cls_surjective.forall.2 fun f m => ⟨(), f, by simpa using m⟩⟩
  | succ N ih =>
    obtain ⟨T, t, a, ih⟩ := ih fun j h => l j (by omega)
    obtain ⟨R, r, b, h⟩ := h (d + N • u)
    refine ⟨T × R, fun p => r p.2 + S (t p.1), by grw [ENat.card_prod, a, b, l N (by omega), pow_succ], fun w m => ?_⟩
    obtain ⟨j, g, hg, rfl⟩ := h w (by rwa [add_assoc, ← succ_nsmul])
    obtain ⟨i, f, m, e⟩ := ih _ hg
    exact ⟨(i, j), f, m, by rw [← hS, e, map_add, hS, pow_succ', mul_assoc, add_assoc]⟩

end Layer
end
end SteinbergForms.Leaf.Morse
