import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.LinePoint

noncomputable section
namespace GaussianFoundations.Points.Construction.Values
open Filter LineBundle Modules Lin.Sub
variable {k : Type} [Field k] [Ground k] [CharZero k] {L : Lin} [Ranked L] [Module k L.M] [Linear k L] {A B C : Values k L} {ξ η : LineBundle (M k)}
  {T U V : Finset (Tors k)} {f g : Module.End k L.M}

theorem eq_on (p : 0 < ξ.deg) (l : ξ.deg = U.card) (s : U ⊆ T) {x y} (h : x ∈ A.on ξ T) (h' : y ∈ A.on ξ T) (e : ∀ i : U, x ⟨i, s i.2⟩ = y ⟨i, s i.2⟩) (i) :
    x i = y i := by
  obtain ⟨v, m, q⟩ := (mem_iff p).1 (sub_mem h h')
  exact sub_eq_zero.1 ((congrFun q i).symm.trans (eq_zero m p l.le (fun z a => (congrFun q ⟨z, s a⟩).trans (sub_eq_zero.2 (e ⟨z, a⟩))) _))

theorem Square.extend (h : A.Square B C) (p : 0 < ξ.deg) (q : 0 < η.deg) (u : ξ.deg = U.card) (v : η.deg = V.card) : ∀ᶠ T in atTop,
    (∀ x ∈ (A.on ξ T).tens (B.on η T), (fun i => x (i, i)) ∈ C.on (ξ * η) T) ∧ ∃ (s : U ⊆ T) (t : V ⊆ T),
      ∀ y : U × V → L.M, ∃ x ∈ (A.on ξ T).tens (B.on η T), ∀ i j, x (⟨i.1, s i.2⟩, ⟨j.1, t j.2⟩) = y (i, j) := by
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_card (U.card + V.card)] with T s t c
  have r := h (F := T) u v (by omega) (by omega) Subtype.val_injective (by omega)
  let f : Mat (T × T) (U × V) := .pull fun a => (⟨a.1, s a.1.2⟩, ⟨a.2, t a.2.2⟩)
  have e := rk_map_eq (f := f) (X := (A.on ξ T).tens (B.on η T)) fun x m z => funext fun a =>
    eq_on q v t ((mem_tens.1 m).2 a.1) (zero_mem _) (fun j => eq_on p u s ((mem_tens.1 m).1 _) (zero_mem _) (fun i => by simpa [f] using congrFun z (i, j)) _) _
  have a := eq_of_le_of_rk_le inf_le_left (le_trans (e.ge.trans ((rk_le_card _).trans (by simp))) r)
  have b := eq_of_le_of_rk_le le_top (le_trans (by simp) ((r.trans (rk_mono inf_le_left)).trans e.ge))
  refine ⟨fun x m => by simpa using (mem_inf.1 (a.ge m)).2, s, t, fun y => ?_⟩
  obtain ⟨x, m, rfl⟩ := b.ge (mem_top (x := y))
  exact ⟨x, m, by simp [f]⟩

open Classical in
theorem in_kept (h : ∀ (ξ : LineBundle (M k)) (T : Finset (Tors k)) j u, 0 < ξ.deg → ξ.deg = T.card → A.OpSec A.gen ξ u →
    (∀ i : T, u i = if i = j then 1 else 0) → ∀ z, Commute g (u z)) : A.ValuesInClass (kept g) := fun {ξ _ _ _ z} e p _ _ x m₀ => by
  replace p : 0 < ξ.deg := by omega
  obtain ⟨T, l⟩ := exists_card p
  obtain ⟨v, m, rfl⟩ := (mem_iff p).1 m₀
  choose u o n e using ValuesInClass.exists_lagrange A.in_gen p l
  have s (x : T → L.M) := sum_mem (t := .univ) fun j _ => n j (x j)
  refine (mem_iff p).2 ⟨_, s fun j => g (v j), funext fun i => ?_⟩
  have := sub_eq_zero.1 (eq_zero (sub_mem m (s (v ·))) p l.le (fun z a => by simp [e _ ⟨z, a⟩, DFunLike.ite_apply]) (z i))
  simp only [this, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (h ξ T j _ p l ⟨o j, n j⟩ (e j) _).eq.symm _

namespace Square
variable (h : A.Square B C)
include h

theorem kept_right (m : f ∈ ops k A.gen) : B.ValuesInClass (kept f) := in_kept fun η V j u q c o e z => by
  suffices A.ValuesInClass (kept (u z)) from (commute_of_kept (ops_mono m (ValuesInClass.gen_le this))).symm
  intro ξ _ F _ y d p _ _ x m₀
  replace p : 0 < ξ.deg := by omega
  obtain ⟨U, l⟩ := exists_card p
  obtain ⟨v, m, rfl⟩ := (mem_iff p).1 m₀
  obtain ⟨W, a, b⟩ := exists_finset y {z}
  obtain ⟨T, ⟨-, s, t, r⟩, w⟩ := ((Square.extend h p q l c).and (eventually_ge_atTop W)).exists
  obtain ⟨x, n, r⟩ := r fun a => u a.2 (v a.1)
  have k (i : T) := eq_on q c t ((mem_tens.1 n).2 i) (o.mem (v i) T) fun j => eq_on (y := fun i => u j (v i)) p l s ((mem_tens.1 n).1 _)
    (by rw [e]; split; exacts [m T, fun_zero_mem _]) (r · j) i
  exact (A.eq_map ξ fun i => w (b i)).ge ⟨_, (mem_tens.1 n).1 ⟨z, w (a (by simp))⟩, by simp [k]⟩

theorem commute (m : f ∈ ops k A.gen) (n : g ∈ ops k B.gen) : Commute f g := commute_of_kept (ops_mono n (ValuesInClass.gen_le (kept_right h m)))

theorem kept_left (n : g ∈ ops k B.gen) : A.ValuesInClass (kept g) := in_kept fun _ _ _ _ _ _ o _ z => (commute h (o.op z) n).symm

theorem models {P Q} (p : A.HasPoint P) (q : B.HasPoint Q) :
    ∃ w : LPoint (Fin 2 → M k) L, w.Full ∧ w.point (· 0) = P ∧ w.point (· 1) = Q ∧ C.Models w (fun p => p 0 + p 1) 1 := by
  obtain ⟨c, x, y, a, p⟩ := p
  obtain ⟨d, x', y', b, q⟩ := q
  obtain ⟨w, f, l, -⟩ := exists_point (X := Fin 2 → M k) ![x, x'] ![y, y'] (Fin.forall_fin_two.2 ⟨ops_top a.x, ops_top b.x⟩)
    (Fin.forall_fin_two.2 ⟨ops_top a.y, ops_top b.y⟩) (show ∀ _ _ : Fin 2, _ by simp [Fin.forall_fin_two, commute h a.x b.x, (commute h a.x b.x).symm])
    (show ∀ _ _ : Fin 2, _ by simp [Fin.forall_fin_two, a.commute, b.commute, commute h a.x b.y, (commute h a.y b.x).symm])
    (show ∀ _ _ : Fin 2, _ by simp [Fin.forall_fin_two, commute h a.y b.y, (commute h a.y b.y).symm])
    (Fin.forall_fin_two.2 ⟨a.equation, b.equation⟩)
  obtain rfl : w.point (· 0) = P := Point.ext (w.point_line.trans (Lin.Sub.ext fun v => (l (0 : Fin 2) v).trans (p v).symm))
  obtain rfl : w.point (· 1) = Q := Point.ext (w.point_line.trans (Lin.Sub.ext fun v => (l (1 : Fin 2) v).trans (q v).symm))
  replace p := a.matches p; replace q := b.matches q
  rw [w.toL_point (by fun_prop)] at p q
  refine ⟨w, f, rfl, rfl, c.mul d, _, fun p => ⟨dual (p 0) * dual (p 1), by simp [dual_add], ?_⟩, fun z e => ?_, p.comp.mul q.comp fun ξ η p q => ?_⟩
  · simp [cover]
  · rw [one_smul] at e; simp [e, a.zero, b.zero]
  obtain ⟨U, u⟩ := exists_card p; obtain ⟨V, v⟩ := exists_card q
  filter_upwards [extend h p q u v] with T ⟨r, s, t, _⟩ x m
  refine mem_gauge.2 (r (fun i => c i.1 (d i.2 (x i))) (mem_tens.2 ⟨fun j => ?_, fun i => ?_⟩))
  · convert ValuesInClass.on (kept_left h (b.op j)) p (u.trans_le (mod_cast Finset.card_le_card s)) _ (mem_gauge.1 ((mem_tens.1 m).1 j)) using 2
    exact LinearMap.congr_fun (commute h (a.op _) (b.op _)).eq _
  · exact ValuesInClass.on (kept_right h (a.op i)) q (v.trans_le (mod_cast Finset.card_le_card t)) _ (mem_gauge.1 ((mem_tens.1 m).2 i))

end Square
end GaussianFoundations.Points.Construction.Values
