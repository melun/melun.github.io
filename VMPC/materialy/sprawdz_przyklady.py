"""Dokładny rachunek dla dwóch kontrprzykładów i odczyt zapisanych wyników SAT."""

from fractions import Fraction
from math import factorial
from pathlib import Path


def sprawdz_koszt(n):
    budzet = n ** 2
    srednia = factorial(n) // factorial(7 * n // 8)
    koszt_wyjatku = budzet + n * (srednia - budzet)
    assert budzet < srednia < koszt_wyjatku
    assert ((n - 1) * budzet + koszt_wyjatku) == n * srednia
    szybkie = Fraction(n - 1, n)
    print(f"n = {n}: średnia równa K(n), udział kosztów do n² wynosi {szybkie}.")


def sprawdz_iloczyn(n):
    iloczyn = Fraction(1)
    for mianownik in range(n, 1, -1):
        czynnik = Fraction(mianownik - 1, mianownik)
        assert 0 < czynnik < 1
        iloczyn *= czynnik
    assert iloczyn == Fraction(1, n)
    print(f"n = {n}: iloczyn {n - 1} czynników wynosi {iloczyn}.")


def sprawdz_pomiary():
    dane = Path(__file__).with_name("sat-data.txt")
    oczekiwane = {26: (28, 28), 28: (12, 28), 30: (3, 14)}
    odczytane = {}
    for wiersz in dane.read_text(encoding="utf-8").splitlines():
        if not wiersz.startswith("SAT "):
            continue
        pola = wiersz.split()
        n = int(pola[1])
        if n in oczekiwane:
            etykieta, lista = pola[4].split(":")
            statusy = lista.split(",")
            assert etykieta == "status" and set(statusy) <= {"S", "U"}
            assert len(statusy) == int(pola[2])
            odczytane[n] = (statusy.count("S"), len(statusy))
    assert odczytane == oczekiwane
    for n, (ile, wszystkie) in sorted(odczytane.items()):
        print(f"n = {n}: solver zakończył {ile} z {wszystkie} prób w limicie czasu.")


if __name__ == "__main__":
    for rozmiar in (24, 256, 1000):
        sprawdz_koszt(rozmiar)
        sprawdz_iloczyn(rozmiar)
    sprawdz_pomiary()
