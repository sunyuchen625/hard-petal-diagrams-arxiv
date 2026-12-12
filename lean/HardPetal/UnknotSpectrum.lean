import HardPetal.Basic
import HardPetal.Moves
import HardPetal.Obstruction
import HardPetal.LinearFamily
import HardPetal.GammaSuperRigid
import HardPetal.InsertionPeak
import HardPetal.Nonincreasing

namespace HardPetal

def gammaWord : Word := [0, 2, 4, 7, 3, 8, 6, 1, 5]
def omega9Word : Word := [0, 2, 5, 3, 8, 1, 7, 4, 6]
def omega11Word : Word := [0, 9, 1, 7, 4, 6, 10, 2, 5, 3, 8]
def omega13Word : Word := [0, 11, 1, 7, 4, 6, 10, 2, 5, 3, 8, 12, 9]
def omega15Word : Word := [0, 13, 11, 1, 7, 4, 6, 14, 2, 5, 3, 8, 10, 12, 9]
def alpha4Word : Word := [0, 2, 4, 1, 5, 7, 3, 8, 6]
def alpha6Word : Word := [0, 2, 4, 6, 8, 1, 9, 11, 3, 5, 7, 12, 10]
def alpha8Word : Word := [0, 2, 4, 6, 8, 10, 12, 1, 13, 15, 3, 5, 7, 9, 11, 16, 14]
def alpha10Word : Word := [0, 2, 4, 6, 8, 10, 12, 14, 16, 1, 17, 19, 3, 5, 7, 9, 11, 13, 15, 20, 18]
def adams11Word : Word := [0, 8, 2, 4, 6, 9, 1, 3, 7, 10, 5]

def orbitAlpha4 : List Word :=
  [ [0, 2, 4, 1, 5, 7, 3, 8, 6], [0, 2, 4, 7, 5, 1, 6, 8, 3], [0, 2, 5, 3, 8, 4, 6, 1, 7]
  , [0, 2, 6, 3, 5, 7, 1, 8, 4], [0, 2, 7, 3, 1, 4, 6, 8, 5], [0, 2, 8, 3, 5, 1, 6, 4, 7]
  , [0, 3, 1, 6, 2, 4, 8, 5, 7], [0, 3, 5, 7, 4, 8, 1, 6, 2], [0, 4, 1, 3, 5, 8, 6, 2, 7]
  , [0, 4, 6, 2, 7, 5, 8, 1, 3], [0, 5, 1, 3, 7, 4, 6, 8, 2], [0, 5, 1, 8, 2, 4, 6, 3, 7]
  , [0, 5, 3, 6, 8, 1, 7, 2, 4], [0, 5, 7, 2, 8, 1, 3, 6, 4], [0, 6, 1, 3, 8, 4, 2, 5, 7]
  , [0, 6, 8, 1, 4, 2, 7, 3, 5], [0, 7, 1, 3, 5, 2, 6, 8, 4], [0, 7, 3, 8, 1, 5, 2, 4, 6] ]

def orbitAlpha8 : List Word :=
  [ [0, 2, 4, 6, 8, 10, 12, 1, 13, 15, 3, 5, 7, 9, 11, 16, 14]
  , [0, 2, 4, 6, 8, 10, 12, 15, 13, 1, 3, 5, 7, 9, 14, 16, 11]
  , [0, 2, 4, 6, 8, 10, 13, 11, 16, 1, 3, 5, 7, 12, 14, 9, 15]
  , [0, 2, 4, 6, 8, 10, 16, 11, 13, 1, 3, 5, 7, 9, 14, 12, 15]
  , [0, 2, 4, 6, 8, 11, 9, 14, 16, 1, 3, 5, 10, 12, 7, 13, 15]
  , [0, 2, 4, 6, 8, 13, 11, 14, 16, 1, 3, 5, 7, 9, 15, 10, 12]
  , [0, 2, 4, 6, 8, 13, 15, 10, 16, 1, 3, 5, 7, 9, 11, 14, 12]
  , [0, 2, 4, 6, 8, 14, 9, 11, 16, 1, 3, 5, 7, 12, 10, 13, 15]
  , [0, 2, 4, 6, 9, 7, 12, 14, 16, 1, 3, 8, 10, 5, 11, 13, 15]
  , [0, 2, 4, 6, 11, 9, 12, 14, 16, 1, 3, 5, 7, 13, 8, 10, 15]
  , [0, 2, 4, 6, 11, 13, 8, 14, 16, 1, 3, 5, 7, 9, 12, 10, 15]
  , [0, 2, 4, 6, 12, 7, 9, 14, 16, 1, 3, 5, 10, 8, 11, 13, 15]
  , [0, 2, 4, 7, 5, 10, 12, 14, 16, 1, 6, 8, 3, 9, 11, 13, 15]
  , [0, 2, 4, 9, 7, 10, 12, 14, 16, 1, 3, 5, 11, 6, 8, 13, 15]
  , [0, 2, 4, 9, 11, 6, 12, 14, 16, 1, 3, 5, 7, 10, 8, 13, 15]
  , [0, 2, 4, 10, 5, 7, 12, 14, 16, 1, 3, 8, 6, 9, 11, 13, 15]
  , [0, 2, 5, 3, 8, 10, 12, 14, 16, 4, 6, 1, 7, 9, 11, 13, 15]
  , [0, 2, 7, 5, 8, 10, 12, 14, 16, 1, 3, 9, 4, 6, 11, 13, 15]
  , [0, 2, 7, 9, 4, 10, 12, 14, 16, 1, 3, 5, 8, 6, 11, 13, 15]
  , [0, 2, 7, 9, 11, 13, 15, 3, 1, 4, 6, 8, 10, 12, 14, 16, 5]
  , [0, 2, 8, 3, 5, 10, 12, 14, 16, 1, 6, 4, 7, 9, 11, 13, 15]
  , [0, 2, 14, 3, 5, 7, 9, 11, 13, 15, 1, 16, 4, 6, 8, 10, 12]
  , [0, 3, 1, 6, 8, 10, 12, 14, 2, 4, 16, 5, 7, 9, 11, 13, 15]
  , [0, 3, 5, 7, 9, 11, 13, 15, 4, 16, 1, 6, 8, 10, 12, 14, 2]
  , [0, 5, 3, 6, 8, 10, 12, 14, 16, 1, 7, 2, 4, 9, 11, 13, 15]
  , [0, 5, 7, 2, 8, 10, 12, 14, 16, 1, 3, 6, 4, 9, 11, 13, 15]
  , [0, 5, 7, 9, 11, 13, 1, 3, 15, 4, 6, 8, 10, 12, 14, 16, 2]
  , [0, 5, 7, 9, 11, 13, 1, 16, 2, 4, 6, 8, 10, 12, 14, 3, 15]
  , [0, 6, 1, 3, 8, 10, 12, 14, 16, 4, 2, 5, 7, 9, 11, 13, 15]
  , [0, 6, 8, 10, 12, 14, 16, 1, 4, 2, 7, 9, 11, 13, 15, 3, 5]
  , [0, 12, 1, 3, 5, 7, 9, 11, 13, 16, 14, 2, 4, 6, 8, 10, 15]
  , [0, 12, 14, 2, 4, 6, 8, 10, 15, 13, 16, 1, 3, 5, 7, 9, 11]
  , [0, 15, 1, 3, 5, 7, 9, 11, 13, 2, 14, 16, 4, 6, 8, 10, 12]
  , [0, 15, 3, 5, 7, 9, 11, 16, 1, 13, 2, 4, 6, 8, 10, 12, 14] ]

def orbitOmega9 : List Word :=
  [ [0, 2, 5, 3, 8, 1, 7, 4, 6], [0, 2, 5, 7, 1, 8, 4, 6, 3], [0, 2, 5, 7, 4, 1, 3, 8, 6]
  , [0, 2, 7, 5, 8, 1, 4, 6, 3], [0, 2, 8, 5, 7, 1, 3, 6, 4], [0, 2, 8, 5, 7, 3, 1, 4, 6]
  , [0, 3, 1, 6, 8, 5, 2, 4, 7], [0, 3, 5, 2, 8, 1, 6, 4, 7], [0, 3, 5, 8, 1, 7, 4, 6, 2]
  , [0, 3, 5, 8, 6, 2, 4, 1, 7], [0, 5, 3, 6, 8, 2, 4, 1, 7], [0, 5, 7, 4, 1, 3, 6, 8, 2]
  , [0, 6, 3, 5, 1, 8, 2, 4, 7], [0, 6, 3, 5, 8, 1, 4, 2, 7], [0, 6, 8, 2, 4, 7, 5, 1, 3]
  , [0, 6, 8, 4, 2, 5, 7, 1, 3], [0, 7, 1, 3, 6, 8, 5, 2, 4], [0, 7, 3, 5, 2, 8, 1, 4, 6] ]

def orbitOmega11 : List Word :=
  [ [0, 2, 6, 9, 1, 10, 4, 7, 5, 8, 3], [0, 2, 10, 5, 8, 6, 9, 3, 1, 4, 7]
  , [0, 3, 1, 4, 9, 7, 10, 2, 6, 8, 5], [0, 3, 1, 4, 10, 7, 9, 2, 5, 8, 6]
  , [0, 3, 1, 6, 9, 7, 10, 5, 2, 4, 8], [0, 3, 6, 4, 9, 1, 10, 2, 8, 5, 7]
  , [0, 3, 6, 10, 1, 9, 4, 7, 5, 8, 2], [0, 3, 7, 9, 6, 1, 4, 2, 5, 10, 8]
  , [0, 3, 8, 6, 9, 1, 5, 7, 4, 10, 2], [0, 3, 9, 6, 8, 1, 4, 7, 5, 10, 2]
  , [0, 4, 6, 3, 9, 1, 10, 2, 7, 5, 8], [0, 4, 7, 10, 8, 2, 5, 3, 6, 1, 9]
  , [0, 5, 3, 6, 9, 2, 4, 1, 7, 10, 8], [0, 5, 8, 6, 9, 4, 1, 3, 7, 10, 2]
  , [0, 6, 3, 5, 9, 1, 4, 2, 7, 10, 8], [0, 6, 9, 7, 10, 4, 2, 5, 8, 1, 3]
  , [0, 8, 3, 6, 4, 7, 1, 10, 2, 5, 9], [0, 8, 10, 3, 6, 9, 7, 1, 4, 2, 5]
  , [0, 9, 1, 4, 8, 10, 7, 2, 5, 3, 6], [0, 9, 1, 6, 4, 7, 10, 3, 5, 2, 8]
  , [0, 9, 1, 7, 4, 6, 10, 2, 5, 3, 8], [0, 9, 3, 6, 4, 7, 2, 10, 1, 5, 8] ]

def orbitOmega13 : List Word :=
  [ [0, 2, 6, 11, 1, 12, 4, 8, 5, 9, 7, 10, 3], [0, 2, 12, 5, 8, 6, 10, 7, 11, 3, 1, 4, 9]
  , [0, 3, 1, 5, 2, 6, 11, 9, 12, 4, 8, 10, 7], [0, 3, 1, 6, 10, 7, 11, 9, 12, 5, 2, 4, 8]
  , [0, 3, 8, 12, 1, 11, 4, 7, 5, 9, 6, 10, 2], [0, 3, 9, 6, 8, 12, 4, 7, 5, 10, 1, 11, 2]
  , [0, 4, 1, 5, 3, 6, 12, 9, 11, 2, 7, 10, 8], [0, 4, 1, 5, 10, 8, 11, 3, 7, 9, 6, 12, 2]
  , [0, 4, 2, 5, 11, 8, 10, 1, 6, 9, 7, 12, 3], [0, 4, 6, 3, 9, 12, 10, 1, 11, 2, 7, 5, 8]
  , [0, 4, 9, 7, 10, 2, 6, 8, 5, 11, 1, 12, 3], [0, 4, 9, 12, 10, 2, 6, 3, 7, 5, 8, 1, 11]
  , [0, 5, 3, 6, 11, 2, 4, 1, 7, 10, 8, 12, 9], [0, 5, 8, 6, 11, 2, 12, 3, 1, 4, 10, 7, 9]
  , [0, 5, 9, 6, 10, 8, 11, 4, 1, 3, 7, 12, 2], [0, 5, 9, 11, 8, 1, 4, 2, 6, 3, 7, 12, 10]
  , [0, 6, 3, 5, 9, 1, 4, 2, 7, 11, 8, 12, 10], [0, 6, 9, 7, 11, 8, 12, 4, 2, 5, 10, 1, 3]
  , [0, 10, 1, 6, 4, 7, 12, 3, 5, 2, 8, 11, 9], [0, 10, 1, 12, 2, 8, 5, 7, 11, 3, 6, 4, 9]
  , [0, 10, 3, 6, 4, 8, 5, 9, 1, 12, 2, 7, 11], [0, 10, 12, 3, 8, 11, 9, 1, 5, 2, 6, 4, 7]
  , [0, 11, 1, 6, 10, 12, 9, 2, 5, 3, 7, 4, 8], [0, 11, 1, 7, 4, 6, 10, 2, 5, 3, 8, 12, 9]
  , [0, 11, 2, 12, 3, 8, 6, 9, 1, 5, 7, 4, 10], [0, 11, 3, 7, 4, 8, 6, 9, 2, 12, 1, 5, 10] ]

def orbitOmega15 : List Word :=
  [ [0, 2, 4, 1, 7, 5, 3, 8, 14, 11, 13, 6, 9, 12, 10], [0, 2, 4, 9, 7, 10, 13, 6, 8, 5, 11, 1, 14, 12, 3]
  , [0, 2, 7, 5, 8, 11, 4, 6, 3, 9, 14, 12, 10, 1, 13], [0, 2, 10, 13, 1, 14, 4, 6, 8, 5, 11, 9, 7, 12, 3]
  , [0, 2, 14, 5, 3, 1, 6, 12, 9, 11, 4, 7, 10, 8, 13], [0, 2, 14, 5, 10, 8, 6, 12, 9, 11, 13, 3, 1, 4, 7]
  , [0, 3, 1, 6, 8, 10, 7, 13, 11, 9, 14, 5, 2, 4, 12], [0, 3, 6, 4, 9, 11, 13, 10, 1, 14, 12, 2, 8, 5, 7]
  , [0, 3, 6, 14, 1, 13, 4, 9, 7, 5, 11, 8, 10, 12, 2], [0, 3, 11, 13, 10, 1, 6, 4, 2, 8, 5, 7, 9, 14, 12]
  , [0, 5, 3, 1, 7, 4, 6, 8, 13, 11, 14, 2, 10, 12, 9], [0, 5, 3, 6, 9, 2, 4, 1, 7, 12, 10, 8, 14, 11, 13]
  , [0, 5, 7, 9, 6, 12, 10, 8, 13, 4, 1, 3, 11, 14, 2], [0, 5, 11, 8, 10, 3, 6, 9, 7, 12, 14, 1, 13, 4, 2]
  , [0, 6, 3, 5, 7, 12, 10, 13, 1, 9, 11, 8, 14, 4, 2], [0, 6, 3, 5, 13, 1, 4, 2, 7, 9, 11, 8, 14, 12, 10]
  , [0, 6, 4, 2, 7, 13, 10, 12, 5, 8, 11, 9, 14, 1, 3], [0, 6, 11, 9, 7, 13, 10, 12, 14, 4, 2, 5, 8, 1, 3]
  , [0, 8, 10, 7, 13, 3, 1, 14, 5, 2, 4, 6, 11, 9, 12], [0, 8, 11, 14, 12, 2, 4, 6, 3, 9, 7, 5, 10, 1, 13]
  , [0, 12, 3, 1, 14, 4, 10, 7, 9, 2, 5, 8, 6, 11, 13], [0, 12, 3, 8, 6, 4, 10, 7, 9, 11, 1, 14, 2, 5, 13]
  , [0, 12, 14, 1, 6, 4, 7, 10, 3, 5, 2, 8, 13, 11, 9], [0, 12, 14, 7, 10, 13, 11, 1, 3, 5, 2, 8, 6, 4, 9]
  , [0, 13, 1, 4, 12, 14, 11, 2, 7, 5, 3, 9, 6, 8, 10], [0, 13, 3, 5, 7, 4, 10, 8, 6, 11, 2, 14, 1, 9, 12]
  , [0, 13, 3, 9, 6, 8, 1, 4, 7, 5, 10, 12, 14, 11, 2], [0, 13, 4, 1, 3, 5, 10, 8, 11, 14, 7, 9, 6, 12, 2]
  , [0, 13, 11, 1, 7, 4, 6, 14, 2, 5, 3, 8, 10, 12, 9], [0, 13, 11, 2, 14, 1, 3, 8, 6, 9, 12, 5, 7, 4, 10] ]

def orbitAlpha6 : List Word :=
  [ [0, 2, 4, 6, 8, 1, 9, 11, 3, 5, 7, 12, 10], [0, 2, 4, 6, 8, 11, 9, 1, 3, 5, 10, 12, 7]
  , [0, 2, 4, 6, 9, 7, 12, 1, 3, 8, 10, 5, 11], [0, 2, 4, 6, 12, 7, 9, 1, 3, 5, 10, 8, 11]
  , [0, 2, 4, 7, 5, 10, 12, 1, 6, 8, 3, 9, 11], [0, 2, 4, 9, 7, 10, 12, 1, 3, 5, 11, 6, 8]
  , [0, 2, 4, 9, 11, 6, 12, 1, 3, 5, 7, 10, 8], [0, 2, 4, 10, 5, 7, 12, 1, 3, 8, 6, 9, 11]
  , [0, 2, 5, 3, 8, 10, 12, 4, 6, 1, 7, 9, 11], [0, 2, 7, 5, 8, 10, 12, 1, 3, 9, 4, 6, 11]
  , [0, 2, 7, 9, 4, 10, 12, 1, 3, 5, 8, 6, 11], [0, 2, 7, 9, 11, 3, 1, 4, 6, 8, 10, 12, 5]
  , [0, 2, 8, 3, 5, 10, 12, 1, 6, 4, 7, 9, 11], [0, 2, 10, 3, 5, 7, 9, 11, 1, 12, 4, 6, 8]
  , [0, 3, 1, 6, 8, 10, 2, 4, 12, 5, 7, 9, 11], [0, 3, 5, 7, 9, 11, 4, 12, 1, 6, 8, 10, 2]
  , [0, 5, 3, 6, 8, 10, 12, 1, 7, 2, 4, 9, 11], [0, 5, 7, 2, 8, 10, 12, 1, 3, 6, 4, 9, 11]
  , [0, 5, 7, 9, 1, 3, 11, 4, 6, 8, 10, 12, 2], [0, 5, 7, 9, 1, 12, 2, 4, 6, 8, 10, 3, 11]
  , [0, 6, 1, 3, 8, 10, 12, 4, 2, 5, 7, 9, 11], [0, 6, 8, 10, 12, 1, 4, 2, 7, 9, 11, 3, 5]
  , [0, 8, 1, 3, 5, 7, 9, 12, 10, 2, 4, 6, 11], [0, 8, 10, 2, 4, 6, 11, 9, 12, 1, 3, 5, 7]
  , [0, 11, 1, 3, 5, 7, 9, 2, 10, 12, 4, 6, 8], [0, 11, 3, 5, 7, 12, 1, 9, 2, 4, 6, 8, 10] ]

def orbitAdams11 : List Word :=
  [ [0, 8, 2, 4, 6, 9, 1, 3, 7, 10, 5]
  , [0, 3, 7, 9, 1, 4, 6, 8, 2, 10, 5]
  , [0, 6, 1, 9, 3, 5, 7, 10, 2, 4, 8]
  , [0, 3, 5, 7, 1, 9, 4, 10, 2, 6, 8]
  , [0, 3, 5, 9, 1, 7, 2, 10, 4, 6, 8]
  , [0, 8, 3, 9, 1, 5, 7, 10, 2, 4, 6]
  , [0, 5, 7, 9, 1, 4, 6, 10, 2, 8, 3]
  , [0, 4, 6, 9, 1, 3, 5, 10, 7, 2, 8]
  , [0, 3, 9, 4, 1, 6, 8, 10, 2, 5, 7]
  , [0, 2, 4, 9, 6, 1, 7, 10, 3, 5, 8]
  , [0, 3, 6, 8, 1, 4, 10, 5, 2, 7, 9]
  , [0, 6, 9, 2, 4, 7, 10, 1, 3, 8, 5]
  , [0, 6, 3, 8, 10, 1, 4, 7, 9, 2, 5]
  , [0, 2, 7, 4, 10, 5, 8, 1, 3, 6, 9]
  , [0, 2, 5, 8, 10, 3, 6, 1, 7, 4, 9]
  , [0, 2, 5, 8, 10, 1, 6, 3, 9, 4, 7]
  , [0, 4, 7, 2, 8, 5, 10, 1, 3, 6, 9]
  , [0, 5, 2, 8, 3, 6, 10, 1, 4, 7, 9]
  , [0, 2, 4, 7, 10, 1, 5, 8, 3, 9, 6]
  , [0, 3, 6, 8, 10, 4, 1, 7, 2, 5, 9]
  , [0, 2, 6, 9, 4, 10, 7, 1, 3, 5, 8]
  , [0, 6, 1, 4, 8, 10, 2, 5, 7, 9, 3] ]

def orbitAlpha10 : List Word :=
  [ [0, 2, 4, 6, 8, 10, 12, 14, 16, 1, 17, 19, 3, 5, 7, 9, 11, 13, 15, 20, 18]
  , [0, 5, 7, 9, 11, 13, 15, 17, 1, 3, 19, 4, 6, 8, 10, 12, 14, 16, 18, 20, 2]
  , [0, 19, 1, 3, 5, 7, 9, 11, 13, 15, 17, 2, 18, 20, 4, 6, 8, 10, 12, 14, 16]
  , [0, 2, 18, 3, 5, 7, 9, 11, 13, 15, 17, 19, 1, 20, 4, 6, 8, 10, 12, 14, 16]
  , [0, 5, 7, 9, 11, 13, 15, 17, 1, 20, 2, 4, 6, 8, 10, 12, 14, 16, 18, 3, 19]
  , [0, 19, 3, 5, 7, 9, 11, 13, 15, 20, 1, 17, 2, 4, 6, 8, 10, 12, 14, 16, 18]
  , [0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 4, 20, 1, 6, 8, 10, 12, 14, 16, 18, 2]
  , [0, 16, 1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 18, 2, 4, 6, 8, 10, 12, 14, 19]
  , [0, 2, 7, 9, 11, 13, 15, 17, 19, 3, 1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 5]
  , [0, 2, 4, 6, 8, 10, 12, 14, 16, 19, 17, 1, 3, 5, 7, 9, 11, 13, 18, 20, 15]
  , [0, 6, 1, 3, 8, 10, 12, 14, 16, 18, 20, 4, 2, 5, 7, 9, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 12, 17, 19, 14, 20, 1, 3, 5, 7, 9, 11, 13, 15, 18, 16]
  , [0, 5, 3, 6, 8, 10, 12, 14, 16, 18, 20, 1, 7, 2, 4, 9, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 12, 14, 17, 15, 20, 1, 3, 5, 7, 9, 11, 16, 18, 13, 19]
  , [0, 2, 8, 3, 5, 10, 12, 14, 16, 18, 20, 1, 6, 4, 7, 9, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 15, 17, 12, 18, 20, 1, 3, 5, 7, 9, 11, 13, 16, 14, 19]
  , [0, 2, 7, 5, 8, 10, 12, 14, 16, 18, 20, 1, 3, 9, 4, 6, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 12, 15, 13, 18, 20, 1, 3, 5, 7, 9, 14, 16, 11, 17, 19]
  , [0, 2, 4, 10, 5, 7, 12, 14, 16, 18, 20, 1, 3, 8, 6, 9, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 13, 15, 10, 16, 18, 20, 1, 3, 5, 7, 9, 11, 14, 12, 17, 19]
  , [0, 2, 4, 9, 7, 10, 12, 14, 16, 18, 20, 1, 3, 5, 11, 6, 8, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 13, 11, 16, 18, 20, 1, 3, 5, 7, 12, 14, 9, 15, 17, 19]
  , [0, 2, 4, 6, 12, 7, 9, 14, 16, 18, 20, 1, 3, 5, 10, 8, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 11, 13, 8, 14, 16, 18, 20, 1, 3, 5, 7, 9, 12, 10, 15, 17, 19]
  , [0, 2, 4, 6, 11, 9, 12, 14, 16, 18, 20, 1, 3, 5, 7, 13, 8, 10, 15, 17, 19]
  , [0, 2, 4, 6, 8, 11, 9, 14, 16, 18, 20, 1, 3, 5, 10, 12, 7, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 14, 9, 11, 16, 18, 20, 1, 3, 5, 7, 12, 10, 13, 15, 17, 19]
  , [0, 2, 4, 9, 11, 6, 12, 14, 16, 18, 20, 1, 3, 5, 7, 10, 8, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 13, 11, 14, 16, 18, 20, 1, 3, 5, 7, 9, 15, 10, 12, 17, 19]
  , [0, 2, 4, 6, 9, 7, 12, 14, 16, 18, 20, 1, 3, 8, 10, 5, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 16, 11, 13, 18, 20, 1, 3, 5, 7, 9, 14, 12, 15, 17, 19]
  , [0, 2, 7, 9, 4, 10, 12, 14, 16, 18, 20, 1, 3, 5, 8, 6, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 15, 13, 16, 18, 20, 1, 3, 5, 7, 9, 11, 17, 12, 14, 19]
  , [0, 2, 4, 7, 5, 10, 12, 14, 16, 18, 20, 1, 6, 8, 3, 9, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 12, 18, 13, 15, 20, 1, 3, 5, 7, 9, 11, 16, 14, 17, 19]
  , [0, 5, 7, 2, 8, 10, 12, 14, 16, 18, 20, 1, 3, 6, 4, 9, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 12, 17, 15, 18, 20, 1, 3, 5, 7, 9, 11, 13, 19, 14, 16]
  , [0, 2, 5, 3, 8, 10, 12, 14, 16, 18, 20, 4, 6, 1, 7, 9, 11, 13, 15, 17, 19]
  , [0, 2, 4, 6, 8, 10, 12, 14, 20, 15, 17, 1, 3, 5, 7, 9, 11, 13, 18, 16, 19]
  , [0, 6, 8, 10, 12, 14, 16, 18, 20, 1, 4, 2, 7, 9, 11, 13, 15, 17, 19, 3, 5]
  , [0, 16, 18, 2, 4, 6, 8, 10, 12, 14, 19, 17, 20, 1, 3, 5, 7, 9, 11, 13, 15]
  , [0, 3, 1, 6, 8, 10, 12, 14, 16, 18, 2, 4, 20, 5, 7, 9, 11, 13, 15, 17, 19] ]

theorem omega9_one_insertion : ReachableWithInsertions 11 1 omega9Word [0] := by
  refine .insert (by decide) (.refl _) ⟨2, 6, false, by decide, by decide, rfl⟩
    (.finish (by decide) ?_)
  exact .of_transcript
    [ .cyc 2, .xMove 4 7, .cyc 2, .tMinus
    , .cyc 4, .xMove 3 6, .cyc 2, .tMinus, .tMinus, .cyc 2, .tMinus, .tMinus
    ] (by decide)

theorem omega9_excess_two :
    ReachableBounded 11 omega9Word [0] ∧
    ∀ q : Word, q.length < 9 → ¬ ReachableBounded 9 omega9Word q := by
  refine ⟨omega9_one_insertion.bounded, ?_⟩
  intro q hq
  exact rigid_orbit_locks_canon 9 (by decide) orbitOmega9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

theorem omega11_one_insertion : ReachableWithInsertions 13 1 omega11Word [0] := by
  refine .insert (by decide) (.refl _) ⟨8, 6, false, by decide, by decide, rfl⟩
    (.finish (by decide) ?_)
  exact .of_transcript
    [ .cyc 8, .xMove 4 7, .cyc 2, .tMinus
    , .cyc 6, .xMove 3 6, .cyc 2, .tMinus, .tMinus, .cyc 4, .tMinus
    , .cyc 3, .tMinus, .cyc 1, .tMinus
    ] (by decide)

theorem omega11_excess_two :
    ReachableBounded 13 omega11Word [0] ∧
    ∀ q : Word, q.length < 11 → ¬ ReachableBounded 11 omega11Word q := by
  refine ⟨omega11_one_insertion.bounded, ?_⟩
  intro q hq
  exact rigid_orbit_locks_canon 11 (by decide) orbitOmega11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

theorem adams11_excess_two :
    ReachableBounded 13 adams11Word [0] ∧
    ∀ q : Word, q.length < 11 → ¬ ReachableBounded 11 adams11Word q := by
  refine ⟨?_, ?_⟩
  · exact reachable_of_verifyTranscriptB 13 adams11Word [0]
      [ .tPlus 5 0 true, .cyc 1, .xMove 1 7, .cyc 2, .tMinus
      , .tPlus 6 1 true, .cyc 11, .xMove 2 8, .cyc 6, .tMinus
      , .cyc 4, .xMove 0 3, .cyc 6, .tMinus, .cyc 5, .tMinus, .cyc 4, .tMinus, .tMinus, .tMinus
      ] (by decide)
  · intro q hq
    exact rigid_orbit_locks_canon 11 (by decide) orbitAdams11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

theorem omega13_excess_two :
    ReachableBounded 15 omega13Word [0] ∧
    ∀ q : Word, q.length < 13 → ¬ ReachableBounded 13 omega13Word q := by
  refine ⟨?_, ?_⟩
  · exact reachable_of_verifyTranscriptB 15 omega13Word [0]
      [ .tPlus 8 6 false, .cyc 8, .xMove 4 7, .cyc 2, .tMinus
      , .cyc 8, .xMove 3 6, .cyc 2, .tMinus, .tMinus, .cyc 6, .tMinus
      , .cyc 5, .tMinus, .cyc 2, .tMinus, .tMinus
      ] (by decide)
  · intro q hq
    exact rigid_orbit_locks_canon 13 (by decide) orbitOmega13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

theorem omega15_one_insertion : ReachableWithInsertions 17 1 omega15Word [0] := by
  refine .insert (by decide) (.refl _) ⟨9, 6, false, by decide, by decide, rfl⟩
    (.finish (by decide) ?_)
  exact .of_transcript
    [ .cyc 9, .xMove 4 7, .cyc 2, .tMinus
    , .cyc 10, .xMove 3 6, .cyc 2, .tMinus, .tMinus, .cyc 8, .tMinus
    , .cyc 7, .tMinus, .cyc 3, .tMinus, .cyc 4, .tMinus, .tMinus
    ] (by decide)

theorem omega15_excess_two :
    ReachableBounded 17 omega15Word [0] ∧
    ∀ q : Word, q.length < 15 → ¬ ReachableBounded 15 omega15Word q := by
  refine ⟨omega15_one_insertion.bounded, ?_⟩
  intro q hq
  exact rigid_orbit_locks_canon 15 (by decide) orbitOmega15
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

theorem alpha4_excess_two :
    ReachableBounded 11 alpha4Word [0] ∧
    ∀ q : Word, q.length < 9 → ¬ ReachableBounded 9 alpha4Word q := by
  refine ⟨?_, ?_⟩
  · exact reachable_of_verifyTranscriptB 11 alpha4Word [0]
      [ .tPlus 7 5 false, .cyc 10, .xMove 6 9, .cyc 10, .tMinus
      , .cyc 5, .xMove 0 6, .cyc 2, .tMinus, .tMinus, .cyc 2, .tMinus, .cyc 2, .tMinus
      ] (by decide)
  · intro q hq
    exact rigid_orbit_locks_canon 9 (by decide) orbitAlpha4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

theorem alpha6_hard_trefoil :
    ReachableBounded 15 alpha6Word (linearWord 2) ∧
    ∀ q : Word, q.length < 13 → ¬ ReachableBounded 13 alpha6Word q := by
  refine ⟨?_, ?_⟩
  · have hL5 : linearWord 2 = [0, 2, 4, 1, 3] := by decide
    rw [hL5]
    exact reachable_of_verifyTranscriptB 15 alpha6Word [0, 2, 4, 1, 3]
      [ .tPlus 11 9 false, .cyc 14, .xMove 10 13, .cyc 14, .tMinus
      , .cyc 7, .xMove 0 10, .cyc 4, .tMinus, .tMinus, .cyc 4, .tMinus
      , .cyc 6, .tMinus, .cyc 2
      ] (by decide)
  · intro q hq
    exact rigid_orbit_locks_canon 13 (by decide) orbitAlpha6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq

theorem alpha8_reduces_to_7petal :
    ReachableBounded 19 alpha8Word [0, 2, 5, 1, 4, 6, 3] := by
  have h1 : ReachableBounded 19 alpha8Word (linearWord 4) := by
    have hL9 : linearWord 4 = [0, 2, 4, 6, 8, 1, 3, 5, 7] := by decide
    rw [hL9]
    exact reachable_of_verifyTranscriptB 19 alpha8Word [0, 2, 4, 6, 8, 1, 3, 5, 7]
      [ .tPlus 15 13 false, .cyc 18, .xMove 14 17, .cyc 18, .tMinus
      , .cyc 9, .xMove 0 14, .cyc 6, .tMinus, .tMinus, .cyc 6, .tMinus
      , .cyc 10, .tMinus, .cyc 4
      ] (by decide)
  exact ReachableBounded.trans h1 (L9_reduces.mono (by decide : 13 ≤ 19))

theorem alpha8_excess_two :
    ReachableBounded 19 alpha8Word [0, 2, 5, 1, 4, 6, 3] ∧
    ∀ q : Word, q.length < 17 → ¬ ReachableBounded 17 alpha8Word q :=
  ⟨alpha8_reduces_to_7petal,
    fun _ hq => rigid_orbit_locks_canon 17 (by decide) orbitAlpha8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq⟩

theorem alpha10_reduces_to_9petal :
    ReachableBounded 23 alpha10Word [0, 2, 7, 3, 5, 1, 6, 8, 4] := by
  have h1 : ReachableBounded 23 alpha10Word (linearWord 6) := by
    have hL13 : linearWord 6 = [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11] := by decide
    rw [hL13]
    exact reachable_of_verifyTranscriptB 23 alpha10Word [0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11]
      [ .tPlus 19 17 false, .cyc 22, .xMove 18 21, .cyc 22, .tMinus
      , .cyc 11, .xMove 0 18, .cyc 8, .tMinus, .tMinus, .cyc 8, .tMinus
      , .cyc 14, .tMinus, .cyc 6
      ] (by decide)
  exact ReachableBounded.trans h1 (L13_reduces.mono (by decide : 17 ≤ 23))

theorem alpha10_excess_two :
    ReachableBounded 23 alpha10Word [0, 2, 7, 3, 5, 1, 6, 8, 4] ∧
    ∀ q : Word, q.length < 21 → ¬ ReachableBounded 21 alpha10Word q :=
  ⟨alpha10_reduces_to_9petal,
    fun _ hq => rigid_orbit_locks_canon 21 (by decide) orbitAlpha10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq⟩

def gamma11Word : Word := [0, 2, 4, 6, 7, 9, 3, 10, 8, 1, 5]
def gamma13Word : Word := [0, 2, 4, 6, 9, 11, 3, 7, 8, 12, 10, 1, 5]

private theorem gamma_first_insertion : TPlusStep gammaWord gamma11Word :=
  ⟨3, 6, false, by decide, by decide, rfl⟩

private theorem gamma_second_insertion : TPlusStep gamma11Word gamma13Word :=
  ⟨7, 7, false, by decide, by decide, rfl⟩

theorem gamma13_nonincreasing : ReachableNonincreasing gamma13Word [0] :=
  ReachableNonincreasing.of_transcript
    [ .cyc 10, .xMove 8 11, .cyc 12, .tMinus
    , .cyc 1, .xMove 3 6, .cyc 2, .tMinus, .tMinus, .cyc 2, .tMinus
    , .cyc 4, .tMinus, .tMinus
    ] (by decide)

theorem gamma13_zero_insertions : ReachableWithInsertions 13 0 gamma13Word [0] :=
  .finish (by decide) gamma13_nonincreasing

private theorem gamma13_reduces : ReachableBounded 13 gamma13Word [0] :=
  gamma13_zero_insertions.bounded

private theorem gamma11_one_insertion : ReachableWithInsertions 13 1 gamma11Word [0] :=
  .insert (by decide) (.refl _) gamma_second_insertion gamma13_zero_insertions

private theorem gamma_two_insertions : ReachableWithInsertions 13 2 gammaWord [0] :=
  .insert (by decide) (.refl _) gamma_first_insertion gamma11_one_insertion

theorem gamma_reduces : ReachableBounded 13 gammaWord [0] := gamma_two_insertions.bounded

theorem gamma_excess_four :
    ReachableBounded 13 gammaWord [0] ∧
    ∀ q : Word, q.length < 9 → ¬ ReachableBounded 11 gammaWord q :=
  ⟨gamma_reduces, by simpa [gammaWord, g0Word] using gamma_super_rigid_locks⟩

theorem gamma_insertion_excess_chain :
    HasExcess 1 gammaWord 4 ∧ HasExcess 1 gamma11Word 2 ∧ HasExcess 1 gamma13Word 0 := by
  have h9 : HasExcess 1 gammaWord 4 :=
    HasLeastPeak.of_odd_cap (B := 11) (by decide) ((isPetalWordB_true_iff gammaWord).mp (by decide))
      rfl gamma_reduces (fun v hv => gamma_excess_four.2 v (by omega))
  have h11 : HasExcess 1 gamma11Word 2 := (Insertions.refl.snoc gamma_first_insertion).excess h9
  exact ⟨h9, h11, (Insertions.refl.snoc gamma_second_insertion).excess h11⟩

/-- For the specified endpoint [0], each displayed starting word has least cap 13. -/
theorem gamma_insertion_peaks_to_zero (B : Nat) :
    (ReachableBounded B gammaWord [0] ↔ 13 ≤ B) ∧
    (ReachableBounded B gamma11Word [0] ↔ 13 ≤ B) ∧
    (ReachableBounded B gamma13Word [0] ↔ 13 ≤ B) := by
  have toZero {p : Word} (peak : HasLeastPeak 1 p 13) (upper : ReachableBounded 13 p [0]) :
      ReachableBounded B p [0] ↔ 13 ≤ B :=
    ⟨fun path => (peak B).mp ⟨[0], rfl, path⟩, fun hB => upper.mono hB⟩
  obtain ⟨h9, h11, h13⟩ := gamma_insertion_excess_chain
  exact ⟨toZero h9 gamma_reduces, toZero h11 gamma11_one_insertion.bounded, toZero h13 gamma13_reduces⟩

theorem gamma_min_insertions_chain :
    HasMinInsertions 13 gammaWord (· = [0]) 2 ∧
    HasMinInsertions 13 gamma11Word (· = [0]) 1 ∧
    HasMinInsertions 13 gamma13Word (· = [0]) 0 := by
  refine ⟨⟨⟨[0], rfl, gamma_two_insertions⟩, ?_⟩,
          ⟨⟨[0], rfl, gamma11_one_insertion⟩, ?_⟩,
          ⟨⟨[0], rfl, gamma13_zero_insertions⟩, fun _ _ => Nat.zero_le _⟩⟩
  · rintro k _ rfl path
    have h := (gamma_insertion_peaks_to_zero _).1.mp path.bounded_by_count
    change 13 ≤ 9 + 2*k at h
    omega
  · rintro k _ rfl path
    have h := (gamma_insertion_peaks_to_zero _).2.1.mp path.bounded_by_count
    change 13 ≤ 11 + 2*k at h
    omega

end HardPetal
